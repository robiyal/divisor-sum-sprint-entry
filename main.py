import os
from math import gcd, isqrt


def _primes(limit):
    sieve = bytearray(b"\x01") * limit
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i:limit:i] = b"\x00" * len(range(i * i, limit, i))
    return [i for i in range(2, limit) if sieve[i]]


PRIMES = _primes(8192)
PRE = [p for p in PRIMES if p < 50]
CHUNKS = []
_chunk = 1
_chunk_primes = []
for _p in PRIMES:
    if _p < 50:
        continue
    if _chunk.bit_length() > 1980:
        CHUNKS.append((_chunk, _chunk_primes))
        _chunk = 1
        _chunk_primes = []
    _chunk *= _p
    _chunk_primes.append(_p)
if _chunk_primes:
    CHUNKS.append((_chunk, _chunk_primes))


def jacobi(a, n):
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def is_prime(n):
    # BPSW: strong Miller-Rabin base 2 + strong Lucas (Selfridge).
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    x = pow(2, d, n)
    if x != 1 and x != n - 1:
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    big_d = 5
    while True:
        j = jacobi(big_d, n)
        if j == -1:
            break
        if j == 0:
            return abs(big_d) == n
        big_d = -(big_d + 2) if big_d > 0 else -(big_d - 2)
    q_par = (1 - big_d) // 4
    d = n + 1
    s = (d & -d).bit_length() - 1
    d >>= s
    inv2 = (n + 1) // 2
    u = 1
    v = 1
    qk = q_par % n
    for bit in bin(d)[3:]:
        u = u * v % n
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if bit == "1":
            u, v = (u + v) * inv2 % n, (big_d * u + v) * inv2 % n
            qk = qk * q_par % n
    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if v == 0:
            return True
    return False


def brent_one(n, c=1, y=2):
    r = 1
    q = 1
    g = 1
    ys = y
    x = y
    evals = 0
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        evals += r
        k = 0
        while k < r and g == 1:
            ys = y
            m = r - k
            if m > 64:
                m = 64
            for _ in range(m):
                y = (y * y + c) % n
                q = q * (x - y) % n
            evals += m
            g = gcd(q, n)
            k += 64
        r <<= 1
        if evals > 262144:
            return n
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
    return g


def crt_combine(values, moduli):
    result = values[0] % moduli[0]
    product = moduli[0]
    for value, mod in zip(values[1:], moduli[1:]):
        inv = pow(product, -1, mod)
        t = (value - result) * inv % mod
        result += product * t
        product *= mod
        result %= product
    return result, product


def packed_brent(moduli):
    solved = {}
    active = list(range(len(moduli)))
    c = 1
    starts = {i: 2 for i in active}
    while active:
        if len(active) == 1:
            i = active[0]
            d = brent_one(moduli[i], c, starts[i])
            while d == moduli[i]:
                c += 1
                d = brent_one(moduli[i], c, 2)
            solved[i] = d
            break
        mods = [moduli[i] for i in active]
        y, big_n = crt_combine([starts[i] for i in active], mods)
        r = 1
        q = 1
        evals = 0
        shrunk = False
        while not shrunk:
            x = y
            for _ in range(r):
                y = (y * y + c) % big_n
            evals += r
            k = 0
            while k < r and not shrunk:
                ys = y
                m = r - k
                if m > 64:
                    m = 64
                for _ in range(m):
                    y = (y * y + c) % big_n
                    q = q * (x - y) % big_n
                evals += m
                if gcd(q, big_n) > 1:
                    remaining = []
                    for i in active:
                        mod = moduli[i]
                        g = gcd(q, mod)
                        if g == 1:
                            remaining.append(i)
                            starts[i] = y % mod
                        elif g < mod:
                            solved[i] = g
                        else:
                            yi = ys % mod
                            xi = x % mod
                            gg = 1
                            while gg == 1:
                                yi = (yi * yi + c) % mod
                                gg = gcd(xi - yi, mod)
                            if gg < mod:
                                solved[i] = gg
                            else:
                                remaining.append(i)
                                starts[i] = 2
                    if len(remaining) < len(active):
                        active = remaining
                        shrunk = True
                    else:
                        q = 1
                        c += 1
                        shrunk = True
                k += 64
            r <<= 1
            if evals > 262144 and not shrunk:
                for i in active:
                    d = brent_one(moduli[i], c + 1, 2)
                    while d == moduli[i]:
                        c += 1
                        d = brent_one(moduli[i], c + 1, 2)
                    solved[i] = d
                active = []
                shrunk = True
    return solved


def fermat_factor(n, limit=256):
    a = isqrt(n)
    if a * a == n:
        return a
    for _ in range(limit):
        a += 1
        b2 = a * a - n
        b = isqrt(b2)
        if b * b == b2:
            return a - b
    return None


def pm1_factor(n, bound=3000):
    a = 2
    count = 0
    for p in PRIMES:
        if p > bound:
            break
        q = p
        while q * p <= bound:
            q *= p
        a = pow(a, q, n)
        count += 1
        if count % 64 == 0:
            g = gcd(a - 1, n)
            if 1 < g < n:
                return g
            if g == n:
                return None
    g = gcd(a - 1, n)
    return g if 1 < g < n else None


def strip_sigma(x):
    # Returns (sigma multiplier from small factors, residual).
    sigma = 1
    n = x
    for p in PRE:
        if n % p == 0:
            term = 1
            power = 1
            while n % p == 0:
                n //= p
                power *= p
                term += power
            sigma *= term
            if n == 1:
                return sigma, 1
    for chunk, primes in CHUNKS:
        if n == 1:
            break
        g = gcd(n, chunk)
        if g == 1:
            continue
        for p in primes:
            if p * p > g:
                break
            if g % p == 0:
                term = 1
                power = 1
                while n % p == 0:
                    n //= p
                    power *= p
                    term += power
                sigma *= term
                g //= p
                if g == 1:
                    break
        if g > 1:
            term = 1
            power = 1
            while n % g == 0:
                n //= g
                power *= g
                term += power
            sigma *= term
    return sigma, n


def finish_sigma(sigma, primes):
    primes.sort()
    i = 0
    while i < len(primes):
        j = i
        while j < len(primes) and primes[j] == primes[i]:
            j += 1
        e = j - i
        p = primes[i]
        if e == 1:
            sigma *= p + 1
        else:
            sigma *= (pow(p, e + 1) - 1) // (p - 1)
        i = j
    return sigma


def sigma_all(xs):
    results = {}
    pending = []
    for x in xs:
        sigma, residual = strip_sigma(x)
        if residual == 1:
            results[x] = sigma
        else:
            pending.append([x, sigma, [], [residual]])
    while pending:
        composites = []
        for idx, (x, sigma, primes, stack) in enumerate(pending):
            rest = []
            for m in stack:
                if m == 1:
                    continue
                if m <= 67108864:
                    primes.append(m)
                    continue
                r = isqrt(m)
                if r * r == m:
                    rest.append(r)
                    rest.append(r)
                elif is_prime(m):
                    primes.append(m)
                else:
                    composites.append((idx, m))
            pending[idx][3] = rest
        composite_idx = {i for i, _ in composites}
        still = []
        for idx, item in enumerate(pending):
            if item[3] or idx in composite_idx:
                still.append(item)
            else:
                results[item[0]] = finish_sigma(item[1], item[2])
        if not composites:
            pending = still
            continue
        composites.sort(key=lambda item: -item[1])
        # Dedupe identical residuals: one split serves every copy, and
        # CRT packing needs pairwise coprime moduli.
        by_value = {}
        for item in composites:
            by_value.setdefault(item[1], []).append(item)
        composites = [items[0] for items in by_value.values()]
        splits = []
        remaining = []
        for item in composites:
            m = item[1]
            d = None
            if m > 4503599627370496:
                d = fermat_factor(m) or pm1_factor(m)
            if d is not None and 1 < d < m:
                splits.append((item, d))
            else:
                remaining.append(item)
        composites = remaining
        pos = 0
        while pos < len(composites):
            group = composites[pos:pos + 4]
            pos += 4
            moduli = [m for _, m in group]
            shared = {}
            for a in range(len(moduli)):
                for b in range(a + 1, len(moduli)):
                    g = gcd(moduli[a], moduli[b])
                    if 1 < g < moduli[a]:
                        shared[a] = g
                    if 1 < g < moduli[b]:
                        shared[b] = g
            pack = []
            for j, m in enumerate(moduli):
                if j in shared:
                    splits.append((group[j], shared[j]))
                else:
                    pack.append(j)
            if len(pack) == 1:
                j = pack[0]
                d = brent_one(moduli[j])
                c = 1
                while d == moduli[j]:
                    c += 1
                    d = brent_one(moduli[j], c)
                splits.append((group[j], d))
            elif pack:
                found = packed_brent([moduli[j] for j in pack])
                for local_idx, d in found.items():
                    splits.append((group[pack[local_idx]], d))
        for (idx, m), d in splits:
            for copy_idx, _ in by_value[m]:
                pending[copy_idx][3].append(d)
                pending[copy_idx][3].append(m // d)
        still = []
        for x, sigma, primes, stack in pending:
            if stack:
                still.append([x, sigma, primes, stack])
            elif x not in results:
                results[x] = finish_sigma(sigma, primes)
        pending = still
    return results


def main():
    name = os.listdir("/input")[0]
    with open("/input/" + name, "rb") as fh:
        nums = list(map(int, fh.read().split()))
    xs = nums[1:1 + nums[0]]
    sigmas = sigma_all(list(dict.fromkeys(xs)))
    lines = [str(sigmas[x]) for x in xs]
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open("/output/" + out_name, "wb") as fh:
        fh.write(("\n".join(lines) + "\n").encode())


main()
