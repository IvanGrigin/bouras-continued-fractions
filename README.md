# Denominators of the continued fractions 1/(2 − 3/(3 − 4/(4 − ⋯ ((n−1) − n/t))))

Mohammed Bouras introduced several OEIS sequences as the denominators of

```math
C_n(t)=\cfrac{1}{2-\cfrac{3}{3-\cfrac{4}{4-\cdots\cfrac{\cdots}{(n-1)-\cfrac{n}{t}}}}}
```

for a fixed tail t: [A356247](https://oeis.org/A356247) (t = −1), [A363102](https://oeis.org/A363102) (t = −2), [A362086](https://oeis.org/A362086) (t = −3) and [A356360](https://oeis.org/A356360) (t = n + 1). The entries conjecture that the terms are 1 or prime. For A356247 this was proved by Benoit Cloitre in 2025, and A363102 links a proof sketch by Tom Adamczewski of its first conjecture. This note gives one argument for every integer tail and settles the statements still recorded as conjectures in A356360, A362086 and A363102 on 26 November 2026. The conjectures themselves, including the multiplicity statement for A363102, are checked in Lean 4.

## Results

**Theorem 1 (any integer tail).** Let n ≥ 3 and let t be an integer for which the nested expression is defined, that is, no division by zero occurs. Put D = (n−1)t − n(n−2). Then D ≠ 0, C_n(t) = N/D for an integer N with gcd(N, D) = gcd(D, n!/2), and so the denominator of C_n(t) in lowest terms is

```math
a=\frac{|D|}{\gcd(D,\;n!/2)} .
```

The nested expression is defined whenever t < 0 or t > n(n−2)/(n−1). In particular it is defined for the four tails above.

Up to sign, D is 2n − 1 for t = n + 1, n² − n − 1 for t = −1, n² − 2 for t = −2 and n² + n − 3 for t = −3. Write gpf for the greatest prime factor.

**Corollary 1 (A356360).** For n ≥ 3 the term a(n) is 2n − 1 if 2n − 1 is prime, a(5) = 3, and a(n) = 1 otherwise. This is the conjecture of the entry. In particular every prime from 5 on occurs exactly once, in increasing order, and a(n) = 1 exactly when 2n − 1 is composite and n ≠ 5, which confirms the two remarks of Bill McEachen in the entry.

**Corollary 2 (A362086).** Let D = n² + n − 3 and n ≥ 3. Then a(5) = 9, and for n ≠ 5:

- a(n) = gpf(D) if gpf(D) > n;
- a(n) = p if D = p² or D = 3p² for a prime p;
- a(n) = 1 otherwise.

So, except for the 9, every term is 1 or a prime, as conjectured. The case D = p² occurs only for n = 3. The case D = 3p² means (2n+1)² − 12p² = 13, for example n = 29, p = 17, so the prime 17 occurs three times, at n = 4, 12 and 29.

**Corollary 3 (A363102).** Let D = n² − 2 and n ≥ 3. Then

- a(n) = gpf(D) if gpf(D) > n;
- a(n) = p if n² − 2 = 2p² for a prime p;
- a(n) = 1 otherwise.

So every term is 1 or a prime (Conjecture 1 of the entry). The primes that occur are exactly the primes congruent to ±1 modulo 8. Each of them occurs exactly twice, except the primes p with p² − 2m² = −1 for some integer m, namely 7, 41, 239, 9369319, …, which occur exactly three times, the third time at n = 2m. This proves Conjecture 2 of the entry in a sharper form.

The same reasoning with D = n² − n − 1 gives Cloitre's theorem for A356247.

## 1. Proof of Theorem 1

The map x ↦ k − (k+1)/x is the Möbius transformation of the matrix G_k with rows (k, −(k+1)) and (1, 0). So the inner expression 2 − 3/(3 − ⋯ − n/t) is the image of t under P = G_2 G_3 ⋯ G_{n−1}. Let (c, d) be the top row and (a, b) the bottom row of P. Then C_n(t) = N/D with N = at + b and D = ct + d.

*The top row.* By induction on n, (c, d) = (n−1, −n(n−2)). Indeed, multiplying on the right by G_n turns it into ((n−1)n − n(n−2), −(n+1)(n−1)) = (n, −(n+1)(n−1)). So D = (n−1)t − n(n−2). Since n(n−2) = (n−1)² − 1, we have D = (n−1)(t − n + 1) + 1, hence D ≡ 1 modulo n − 1. In particular D ≠ 0 and gcd(c, D) = 1.

*The determinant.* det G_k = k + 1, so cb − da = det P = 3·4⋯n = n!/2. Therefore

```math
c\,N-a\,D=cb-da=\frac{n!}{2}.
```

*The gcd.* Since c is coprime to D, gcd(N, D) = gcd(cN, D) = gcd(aD + n!/2, D) = gcd(n!/2, D).

*The expression is defined.* Put L_k = k(k−2)/(k−1), so that L_2 = 0. Evaluating from the inside, the tail t of level n is replaced by t′ = (n−1) − n/t of level n − 1. If t < 0, then t′ > n − 1 > L_{n−1}. If t > L_n, then n/t < (n−1)/(n−2), so t′ > (n−1) − (n−1)/(n−2) = L_{n−1}. In both cases t ≠ 0 and the new tail again exceeds the bound of its level, so no division by zero occurs. ∎

## 2. Which primes survive

Let n ≥ 3, let D be a positive integer with D < (n+1)², and let a = D/gcd(D, n!/2). The exponent of a prime p in a is max(0, v_p(D) − v_p(n!/2)).

**Lemma 2.**

1. A prime p > n divides a exactly as often as it divides D. At most one such prime divides D, and only to the first power.
2. Let p be an odd prime with p ≤ n that divides a, and suppose n > 20. Then p² divides D, n < 2p, and D = kp² with k ∈ {1, 2, 3}. In that case no prime larger than n divides D, no other odd prime p′ ≤ n divides a, and the exponent of p in a is v_p(D) − 1.

*Proof.* (1) Such a prime does not divide n!, and two primes above n, equal or not, have product at least (n+1)² > D.

(2) Let j = ⌊n/p⌋ ≥ 1. Then v_p(n!/2) = v_p(n!) ≥ j, so p^(j+1) divides D, and n + 1 ≤ (j+1)p. Hence p^(j+1) ≤ D < ((j+1)p)², that is p^(j−1) < (j+1)². For j ≥ 4 this fails because 3^(j−1) ≥ (j+1)². For j = 3 it forces p = 3 and for j = 2 it forces p ≤ 7. In both cases n < (j+1)p ≤ 21. So j = 1: p ≤ n < 2p, v_p(n!) = 1, and p² divides D. From 2p ≥ n + 1 we get D/p² < 4. The number D = kp² with k ≤ 3 has no prime factor above n. A second such prime p′ would give p²p′² ≤ D < 4p², which is impossible. ∎

## 3. Proofs of the corollaries

*Corollary 1.* Here D = 2n − 1 is odd. If it is a prime, it exceeds n and a = D. If D = uv with 1 < u < v, then u and v are distinct numbers below n, so D divides n!, hence n!/2, and a = 1. If D = u² with u ≥ 5, then 2u ≤ n, so u · 2u divides n! and again a = 1. The remaining case is D = 9, n = 5, where gcd(9, 60) = 3. ∎

*Corollary 2.* D = n² + n − 3 is odd and 0 < D < (n+1)². For n ≤ 20 the statement is checked directly. Let n > 20. If a prime above n divides D, Lemma 2 shows that it is the only prime in a and occurs once; it is then gpf(D). Otherwise a is composed of odd primes p ≤ n, and by Lemma 2 either a = 1 or D = kp² with k ∈ {1, 3}, as D is odd. For n > 20 the prime p is larger than 3, so v_p(D) = 2 and a = p. Finally 4D = (2n+1)² − 13, so D = p² means (2n+1−2p)(2n+1+2p) = 13, which gives n = 3, and D = 3p² means (2n+1)² − 12p² = 13. ∎

*Corollary 3.* D = n² − 2 satisfies 0 < D < (n+1)². If n is even then v_2(D) = 1 ≤ v_2(n!/2) for n ≥ 4, so 2 never divides a. For n ≤ 20 the statement is checked directly. Let n > 20. As before, a is gpf(D) if that exceeds n, and otherwise a = 1 or D = kp² with k ∈ {1, 2, 3}. Now n² − p² = 2 is impossible, and n² − 3p² = 2 is impossible modulo 3. So k = 2, and a = p.

A prime p divides some n² − 2 if and only if 2 is a square modulo p, that is p ≡ ±1 modulo 8. For such p let ±r be the square roots of 2 modulo p with 0 < r < p/2. Then r ≥ 3, and the n < p with p | n² − 2 are n = r and n = p − r. At both of them a(n) = p by the first case. For n ≥ p the value p can only come from n² − 2 = 2p², which has at most one solution n. Writing n = 2m it reads p² − 2m² = −1. ∎

## Lean

`lean/BourasCF.lean` (Lean 4.36.0, Mathlib at commit fc4f59e, about 1000 lines) compiles with no `sorry` and uses only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. In the file n = m + 2, and the continued fraction is the rational number `1 / inner m t`. It contains:

- `den_eq`, `det_eq`, `gcd_num_den`, `cf_den`: Theorem 1, that is the top row, the determinant, gcd(N, D) = gcd(D, n!/2), and the denominator |D| / gcd(D, n!/2);
- `good_of`: the nested expression is defined for t < 0 and for t > n(n−2)/(n−1), so the statements below carry no hypothesis of that kind;
- `A356360`: Corollary 1 in full, including the exception n = 5;
- `A362086`: for n ≠ 5 the term is 1 or a prime;
- `A363102`: every term is 1 or a prime (Conjecture 1);
- `A363102_occurrences`, `pell_unique`, `aSeq_eq`: if a prime p occurs, there is s with 3 ≤ s < p, 3 ≤ p − s and s ≠ p − s such that p occurs exactly at n = s, at n = p − s, and at the at most one n with n² − 2 = 2p² (Conjecture 2: two or three occurrences);
- `A356247`: every term is 1 or a prime (Cloitre's theorem);
- `one_or_prime`: the arithmetic statement behind these, a formal version of Lemma 2 that avoids p-adic valuations.

Not formalised: the descriptions through the greatest prime factor in Corollaries 2 and 3, the statement that the primes occurring in A363102 are exactly those congruent to ±1 modulo 8, and the list 7, 41, 239, … of primes occurring three times.

To check it, run `lake exe cache get` and then `lake build` in the `lean` directory. This was done on a fresh clone of this repository: Lake fetched Mathlib at the pinned commit with its prebuilt cache and reported `Build completed successfully (2054 jobs)`; the log is in `lean/build.log`. `lean/lake-manifest.json` records the exact versions of all dependencies. `lean/check.log` is the output of an earlier check of the same file with `lake env lean`.

## Verification

`python3 verify.py` (standard Python 3, about ten seconds) checks in exact arithmetic:

1. for the four tails and 3 ≤ n < 400, that the nested evaluation is defined and its denominator equals |D| / gcd(D, n!/2);
2. Corollaries 1 to 3, and "1 or a prime" for all four entries, for 3 ≤ n < 12000;
3. the multiplicities of Corollary 3 for all primes up to 6000: three occurrences exactly for 7, 41 and 239;
4. the terms of the four b-files when they are present in the directory (10000 terms each for A363102 and A356247). They are not included here; download them with `for a in 356360 356247 363102 362086; do curl -O https://oeis.org/A$a/b$a.txt; done`.

## Credits and scope

The sequences and conjectures are due to Mohammed Bouras, with remarks by Bill McEachen. For A356247 the formula a(n) = D/gcd(D, n!) and the classification are due to Benoit Cloitre (2025); the method here extends his to an arbitrary tail through the determinant of the Möbius product. Conjecture 1 of A363102 has an earlier proof sketch by Tom Adamczewski, linked from the entry. The record-value conjectures in A362086 and A363102 are not addressed: they depend on the distribution of primes of the form n² − 2 or n² + n − 3. We did not check whether A356360 or A362086 were settled elsewhere, for instance in the OEIS Open benchmark; the entries recorded no proof on 26 November 2026. Prepared with AI assistance (Anthropic Claude). Not refereed.

## References

- T. Adamczewski, [OEIS Open: How many conjectures can language models turn into theorems?](https://arxiv.org/abs/2608.11941), arXiv:2608.11941.
- M. Bouras, [A New Primes-Generating Sequence](https://arxiv.org/abs/2509.09745), arXiv:2509.09745.
- B. Cloitre, [On the sequence A356247](https://oeis.org/A356247/a356247_1.pdf), 2025.
