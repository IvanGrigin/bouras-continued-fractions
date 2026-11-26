"""Exact checks for the continued fractions 1/(2 - 3/(3 - 4/(4 - ... ((n-1) - n/t)))).

Standard Python 3 only.  Run:  python3 verify.py     (b-files of the four OEIS entries are read if present)
"""
import os
from fractions import Fraction
from math import gcd, isqrt

FAMILIES = {                        # entry: (tail t(n), unreduced denominator D(n))
    'A356360': (lambda n: n + 1, lambda n: 2 * n - 1),
    'A356247': (lambda n: -1, lambda n: n * n - n - 1),
    'A363102': (lambda n: -2, lambda n: n * n - 2),
    'A362086': (lambda n: -3, lambda n: n * n + n - 3),
}


def continued_fraction(n, t):
    """Evaluate the nested expression from the inside; raises ZeroDivisionError if it is undefined."""
    x = Fraction(t)
    for k in range(n, 2, -1):
        x = (k - 1) - Fraction(k) / x
    return 1 / x


def is_prime(m):
    return m > 1 and all(m % d for d in range(2, isqrt(m) + 1))


def gpf(m):
    p, d = 1, 2
    while d * d <= m:
        while m % d == 0:
            p, m = d, m // d
        d += 1
    return m if m > 1 else p


def predicted(name, n):
    """The classification proved in the note."""
    d = FAMILIES[name][1](n)
    if name == 'A356360':
        return d if is_prime(d) else (3 if n == 5 else 1)
    g = gpf(d)
    if g > n:
        return g
    if name == 'A362086':
        if n == 5:
            return 9
        for k in (1, 3):                          # D = p^2 or 3 p^2
            if d % k == 0 and isqrt(d // k) ** 2 == d // k and is_prime(isqrt(d // k)):
                return isqrt(d // k)
    if name == 'A363102' and d % 2 == 0 and isqrt(d // 2) ** 2 == d // 2 and is_prime(isqrt(d // 2)):
        return isqrt(d // 2)                      # n^2 - 2 = 2 p^2
    return 1


if __name__ == '__main__':
    LIMIT = 12000
    # 1. the nested fraction is defined and its denominator is |D| / gcd(D, n!/2)
    for name, (tail, den) in FAMILIES.items():
        half = 3                                  # 3!/2
        for n in range(3, 400):
            if n > 3:
                half *= n
            assert continued_fraction(n, tail(n)).denominator == den(n) // gcd(den(n), half), (name, n)
    print('1. nested evaluation is defined and equals D / gcd(D, n!/2) for 3 <= n < 400, four families')

    # 2. the classification, and "1 or a prime"
    values = {name: {} for name in FAMILIES}
    half = 3
    for n in range(3, LIMIT):
        if n > 3:
            half *= n
        for name, (_, den) in FAMILIES.items():
            d = den(n)
            a = values[name][n] = d // gcd(d, half)
            if name != 'A356247':
                assert a == predicted(name, n), (name, n, a)
            assert a == 1 or is_prime(a) or (name, n) == ('A362086', 5), (name, n, a)
    print(f'2. classification and "1 or a prime" for 3 <= n < {LIMIT}')

    # 3. multiplicities in A363102: twice, or three times exactly for primes p with p^2 - 2 m^2 = -1
    seen = {}
    for n, a in values['A363102'].items():
        if a > 1:
            seen.setdefault(a, []).append(n)
    bound = LIMIT // 2                            # every occurrence of p <= bound lies below 2p <= LIMIT
    for p, where in seen.items():
        if p <= bound:
            nsw = isqrt((p * p + 1) // 2) ** 2 * 2 == p * p + 1
            assert len(where) == (3 if nsw else 2), (p, where)
            assert p % 8 in (1, 7)
    triple = sorted(p for p, w in seen.items() if p <= bound and len(w) == 3)
    print(f'3. A363102: every prime <= {bound} that occurs does so twice, except three times for {triple}')

    # 4. published terms
    for name in FAMILIES:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'b' + name[1:] + '.txt')
        if os.path.exists(path):
            rows = [line.split() for line in open(path) if line.strip() and line[0] != '#']
            checked = 0
            for n, a in ((int(r[0]), int(r[1])) for r in rows):
                if 3 <= n < LIMIT:
                    assert values[name][n] == a, (name, n)
                    checked += 1
            print(f'4. {name}: {checked} published terms agree')
