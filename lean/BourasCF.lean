/-
Denominators of the continued fractions 1/(2 - 3/(3 - 4/(4 - ⋯ ((n-1) - n/t)))).

Main results (n = m + 2 throughout):
* `den_eq`        : the unreduced denominator is (n-1)·t - n·(n-2);
* `gcd_num_den`   : gcd(numerator, denominator) = gcd(denominator, n!/2);
* `cf_den`        : hence the reduced denominator is |D| / gcd(D, n!/2);
* `a356360`       : for t = n+1 the denominator is 2n-1 if that is prime, 3 if n = 5, and 1 otherwise.
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace BourasCF

open Nat

/-- Top row `(c, d)` of `G₂ ⋯ G_{n-1}`, `n = m + 2`, where `G_k = [[k, -(k+1)], [1, 0]]`. -/
def top : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => ((top m).1 * ((m : ℤ) + 2) + (top m).2, -((m : ℤ) + 3) * (top m).1)

/-- Bottom row `(a, b)` of the same product. -/
def bot : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | m + 1 => ((bot m).1 * ((m : ℤ) + 2) + (bot m).2, -((m : ℤ) + 3) * (bot m).1)

theorem top_eq (m : ℕ) : top m = ((m : ℤ) + 1, -(((m : ℤ) + 2) * m)) := by
  induction m with
  | zero => simp [top]
  | succ m ih =>
    simp only [top, ih, Prod.mk.injEq]
    constructor <;> push_cast <;> ring

/-- The determinant of the product is `n!/2`. -/
theorem det_eq (m : ℕ) :
    2 * ((top m).1 * (bot m).2 - (top m).2 * (bot m).1) = ((m + 2).factorial : ℤ) := by
  induction m with
  | zero => simp [top, bot]
  | succ m ih =>
    have h : ((m + 1 + 2).factorial : ℤ) = ((m : ℤ) + 3) * ((m + 2).factorial : ℤ) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    rw [h, ← ih]
    simp only [top, bot]
    ring

/-- Unreduced numerator and denominator of the continued fraction with tail `t`. -/
def num (m : ℕ) (t : ℤ) : ℤ := (bot m).1 * t + (bot m).2
def den (m : ℕ) (t : ℤ) : ℤ := (top m).1 * t + (top m).2

theorem den_eq (m : ℕ) (t : ℤ) : den m t = ((m : ℤ) + 1) * t - ((m : ℤ) + 2) * m := by
  simp only [den, top_eq]
  ring

/-- The key identity: the common factor of numerator and denominator is `gcd(D, n!/2)`. -/
theorem gcd_num_den (m : ℕ) (t : ℤ) :
    Int.gcd (num m t) (den m t) = Int.gcd (den m t) (((m + 2).factorial / 2 : ℕ) : ℤ) := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, H = (top m).1 * (bot m).2 - (top m).2 * (bot m).1 := ⟨_, rfl⟩
  have hdet : 2 * H = ((m + 2).factorial : ℤ) := by rw [hH]; exact det_eq m
  have hHalf : (((m + 2).factorial / 2 : ℕ) : ℤ) = H := by
    rw [Int.natCast_ediv]
    omega
  rw [hHalf]
  have key : (top m).1 * num m t - (bot m).1 * den m t = H := by
    rw [hH]; simp only [num, den]; ring
  have cop : den m t - (top m).1 * (t - ((m : ℤ) + 1)) = 1 := by
    rw [den_eq]; simp only [top_eq]; ring
  apply Nat.dvd_antisymm
  · have h1 : (Int.gcd (num m t) (den m t) : ℤ) ∣ den m t := Int.gcd_dvd_right _ _
    have h2 : (Int.gcd (num m t) (den m t) : ℤ) ∣ num m t := Int.gcd_dvd_left _ _
    have h3 : (Int.gcd (num m t) (den m t) : ℤ) ∣ H := by
      rw [← key]
      exact dvd_sub (Dvd.dvd.mul_left h2 _) (Dvd.dvd.mul_left h1 _)
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h1 h3)
  · have h1 : (Int.gcd (den m t) H : ℤ) ∣ den m t := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd (den m t) H : ℤ) ∣ H := Int.gcd_dvd_right _ _
    have h3 : (Int.gcd (den m t) H : ℤ) ∣ (top m).1 * num m t := by
      have e : (top m).1 * num m t = H + (bot m).1 * den m t := by linarith
      rw [e]
      exact dvd_add h2 (Dvd.dvd.mul_left h1 _)
    have hc : IsCoprime (Int.gcd (den m t) H : ℤ) (top m).1 := by
      obtain ⟨k, hk⟩ := h1
      exact ⟨k, -(t - ((m : ℤ) + 1)), by linear_combination cop - hk⟩
    have h4 : (Int.gcd (den m t) H : ℤ) ∣ num m t := hc.dvd_of_dvd_mul_left h3
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h4 h1)

/-! ### The continued fraction itself -/

/-- `inner m t = 2 - 3/(3 - 4/(4 - ⋯ ((n-1) - n/t)))` with `n = m + 2`. -/
def inner : ℕ → ℚ → ℚ
  | 0, t => t
  | m + 1, t => inner m (((m : ℚ) + 2) - ((m : ℚ) + 3) / t)

/-- No division by zero occurs while the nested expression is evaluated from the inside. -/
def Good : ℕ → ℚ → Prop
  | 0, _ => True
  | m + 1, t => t ≠ 0 ∧ Good m (((m : ℚ) + 2) - ((m : ℚ) + 3) / t)

theorem inner_mul (m : ℕ) : ∀ t : ℚ, Good m t →
    inner m t * (((bot m).1 : ℚ) * t + (bot m).2) = ((top m).1 : ℚ) * t + (top m).2 := by
  induction m with
  | zero => intro t _; simp [inner, top, bot]
  | succ m ih =>
    intro t ht
    obtain ⟨ht0, hg⟩ := ht
    have h := ih _ hg
    have hgt : (((m : ℚ) + 2) - ((m : ℚ) + 3) / t) * t = ((m : ℚ) + 2) * t - ((m : ℚ) + 3) := by
      field_simp
    simp only [inner, top, bot]
    push_cast
    linear_combination t * h -
      (inner m (((m : ℚ) + 2) - ((m : ℚ) + 3) / t) * ((bot m).1 : ℚ) - ((top m).1 : ℚ)) * hgt

/-- The value of the continued fraction `1/(2 - 3/(3 - ⋯ - n/t))` is `num / den`. -/
theorem cf_eq (m : ℕ) (t : ℤ) (h : Good m (t : ℚ)) (hD : den m t ≠ 0) :
    1 / inner m (t : ℚ) = (num m t : ℚ) / (den m t : ℚ) := by
  have e : inner m (t : ℚ) * (num m t : ℚ) = (den m t : ℚ) := by
    have := inner_mul m t h
    simp only [num, den]
    push_cast
    exact this
  have hD' : (den m t : ℚ) ≠ 0 := by exact_mod_cast hD
  have hI : inner m (t : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e
    exact hD' e.symm
  rw [div_eq_div_iff hI hD']
  linarith

/-- The reduced denominator of the continued fraction is `|D| / gcd(D, n!/2)`. -/
theorem cf_den (m : ℕ) (t : ℤ) (h : Good m (t : ℚ)) (hD : den m t ≠ 0) :
    (1 / inner m (t : ℚ)).den =
      (den m t).natAbs / Int.gcd (den m t) (((m + 2).factorial / 2 : ℕ) : ℤ) := by
  rw [cf_eq m t h hD, ← Rat.divInt_eq_div, Rat.den_divInt]
  simp only [hD, ↓reduceIte]
  rw [← gcd_num_den, Int.gcd_comm]

/-! ### Unreduced denominators of the four OEIS families -/

theorem den_a356360 (m : ℕ) : den m ((m : ℤ) + 3) = ((2 * m + 3 : ℕ) : ℤ) := by
  rw [den_eq]; push_cast; ring

theorem den_a356247 (m : ℕ) : den m (-1) = -(((m : ℤ) + 2) ^ 2 - ((m : ℤ) + 2) - 1) := by
  rw [den_eq]; ring

theorem den_a363102 (m : ℕ) : den m (-2) = -(((m : ℤ) + 2) ^ 2 - 2) := by
  rw [den_eq]; ring

theorem den_a362086 (m : ℕ) : den m (-3) = -(((m : ℤ) + 2) ^ 2 + ((m : ℤ) + 2) - 3) := by
  rw [den_eq]; ring

/-! ### A356360: the denominator is `2n - 1` if that is prime, and `1` otherwise (except `n = 5`) -/

theorem prime_le_of_dvd_factorial {p : ℕ} (hp : p.Prime) : ∀ n : ℕ, p ∣ n.factorial → p ≤ n
  | 0, h => by
    rw [Nat.factorial_zero] at h
    exact absurd (Nat.le_of_dvd Nat.one_pos h) (by have := hp.two_le; omega)
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact Nat.le_succ_of_le (prime_le_of_dvd_factorial hp n h1)

theorem two_dvd_factorial {n : ℕ} (hn : 2 ≤ n) : 2 ∣ n.factorial :=
  Nat.dvd_factorial (by norm_num) hn

/-- A prime `q > n` is coprime to `n!/2`. -/
theorem gcd_prime (q n : ℕ) (hq : q.Prime) (hn : n < q) (h2 : 2 ≤ n) :
    Nat.gcd q (n.factorial / 2) = 1 := by
  have hnd : ¬ q ∣ n.factorial / 2 := by
    intro h
    have h' : q ∣ n.factorial := dvd_trans h (Nat.div_dvd_of_dvd (two_dvd_factorial h2))
    exact absurd (prime_le_of_dvd_factorial hq n h') (by omega)
  exact (Nat.Prime.coprime_iff_not_dvd hq).mpr hnd

/-- A product of two distinct factors below `n + 1` divides `n!`. -/
theorem mul_dvd_factorial {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ n) :
    a * b ∣ n.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := Nat.mul_factorial_pred (by omega)
  have h3 : a * b ∣ b.factorial := by
    rw [← h2, mul_comm a b]
    exact Nat.mul_dvd_mul_left b h1
  exact dvd_trans h3 (Nat.factorial_dvd_factorial hb)

/-- An odd composite `q = 2n - 1` other than `9` divides `n!/2`. -/
theorem composite_dvd (n : ℕ) (hn : 3 ≤ n) (hq : ¬ (2 * n - 1).Prime) (h9 : 2 * n - 1 ≠ 9) :
    2 * n - 1 ∣ n.factorial / 2 := by
  obtain ⟨q, hqdef⟩ : ∃ q, q = 2 * n - 1 := ⟨_, rfl⟩
  rw [← hqdef] at hq h9 ⊢
  have hq1 : q ≠ 1 := by omega
  have hqpos : 0 < q := by omega
  have hodd : ¬ 2 ∣ q := by omega
  obtain ⟨a, hadef⟩ : ∃ a, a = q.minFac := ⟨_, rfl⟩
  have hap : a.Prime := by rw [hadef]; exact Nat.minFac_prime hq1
  have hadvd : a ∣ q := by rw [hadef]; exact Nat.minFac_dvd q
  obtain ⟨b, hb⟩ := hadvd
  have ha2 : 2 ≤ a := hap.two_le
  have hbpos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0, mul_zero] at hb; omega
    · exact h0
  have hab : a ≤ b := by
    have h := Nat.minFac_le_div hqpos hq
    rw [← hadef, hb, Nat.mul_div_cancel_left b (by omega)] at h
    exact h
  have ha3 : 3 ≤ a := by
    rcases Nat.lt_or_ge a 3 with h | h
    · have : a = 2 := by omega
      rw [this] at hb
      exact absurd ⟨b, hb⟩ hodd
    · exact h
  have hbn : b ≤ n - 1 := by
    have : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha3
    omega
  -- `q ∣ n!`
  have hdvd : q ∣ n.factorial := by
    rcases Nat.lt_or_ge a b with hlt | hge
    · rw [hb]; exact mul_dvd_factorial (by omega) hlt (by omega)
    · have heq : a = b := by omega
      rw [← heq] at hb
      have ha5 : 5 ≤ a := by
        rcases Nat.lt_or_ge a 5 with h | h
        · interval_cases a
          · omega
          · omega
        · exact h
      have h2a : 2 * a ≤ n := by
        have : 5 * a ≤ a * a := Nat.mul_le_mul_right a ha5
        omega
      have h1 : a * (2 * a) ∣ n.factorial := mul_dvd_factorial (by omega) (by omega) h2a
      rw [hb]
      exact dvd_trans ⟨2, by ring⟩ h1
  -- remove the factor 2
  have h2 : 2 ∣ n.factorial := two_dvd_factorial (by omega)
  obtain ⟨k, hk⟩ := h2
  have hcop : Nat.Coprime q 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
  have : n.factorial / 2 = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by norm_num)
  rw [this]
  rw [hk] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- The arithmetic statement behind A356360. -/
theorem a356360_arith (n : ℕ) (hn : 3 ≤ n) :
    (2 * n - 1) / Nat.gcd (2 * n - 1) (n.factorial / 2) =
      if (2 * n - 1).Prime then 2 * n - 1 else if n = 5 then 3 else 1 := by
  by_cases hp : (2 * n - 1).Prime
  · simp only [hp, ↓reduceIte]
    rw [gcd_prime _ n hp (by omega) (by omega), Nat.div_one]
  · simp only [hp, ↓reduceIte]
    by_cases h5 : n = 5
    · subst h5; decide
    · simp only [h5, ↓reduceIte]
      rw [Nat.gcd_eq_left (composite_dvd n hn hp (by omega))]
      exact Nat.div_self (by omega)

/-- **A356360.** For `n ≥ 3` the denominator of `1/(2 - 3/(3 - ⋯ ((n-1) - n/(n+1))))` is
`2n - 1` if `2n - 1` is prime, `3` if `n = 5`, and `1` otherwise.  Here `n = m + 2`. -/
theorem a356360 (m : ℕ) (hm : 1 ≤ m) (h : Good m (((m : ℤ) + 3 : ℤ) : ℚ)) :
    (1 / inner m (((m : ℤ) + 3 : ℤ) : ℚ)).den =
      if (2 * (m + 2) - 1).Prime then 2 * (m + 2) - 1 else if m + 2 = 5 then 3 else 1 := by
  have hD : den m ((m : ℤ) + 3) ≠ 0 := by rw [den_a356360]; exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  rw [cf_den m _ h hD, den_a356360, Int.natAbs_natCast, Int.gcd_natCast_natCast,
    show 2 * m + 3 = 2 * (m + 2) - 1 by omega]
  exact a356360_arith (m + 2) (by omega)

/-! ### Which primes survive in `D / gcd(D, n!/2)` -/

/-- `q ^ j ∣ (j q)!`. -/
theorem pow_dvd_factorial_mul (q : ℕ) (hq : 0 < q) : ∀ j : ℕ, q ^ j ∣ (j * q).factorial
  | 0 => by simp
  | j + 1 => by
    have ih := pow_dvd_factorial_mul q hq j
    have hN : (j + 1) * q ≠ 0 := (Nat.mul_pos (Nat.succ_pos j) hq).ne'
    have h1 : (j * q).factorial ∣ ((j + 1) * q - 1).factorial :=
      Nat.factorial_dvd_factorial (by
        have : (j + 1) * q = j * q + q := by ring
        omega)
    have h2 : (j + 1) * q * ((j + 1) * q - 1).factorial = ((j + 1) * q).factorial :=
      Nat.mul_factorial_pred hN
    rw [← h2, pow_succ, mul_comm (q ^ j) q]
    exact Nat.mul_dvd_mul (Dvd.intro_left (j + 1) rfl) (dvd_trans ih h1)

/-- For odd `q`, `q ^ j ∣ n!/2` as soon as `j q ≤ n`. -/
theorem pow_dvd_half (q j n : ℕ) (hq : 0 < q) (hodd : ¬ 2 ∣ q) (hn : 2 ≤ n) (hj : j * q ≤ n) :
    q ^ j ∣ n.factorial / 2 := by
  have h1 : q ^ j ∣ n.factorial :=
    dvd_trans (pow_dvd_factorial_mul q hq j) (Nat.factorial_dvd_factorial hj)
  obtain ⟨k, hk⟩ := two_dvd_factorial hn
  have hcop : Nat.Coprime (q ^ j) 2 :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
  have e : n.factorial / 2 = k := by rw [hk]; exact Nat.mul_div_cancel_left k (by norm_num)
  rw [e]
  rw [hk] at h1
  exact hcop.dvd_of_dvd_mul_left h1

/-- If `q` divides `D / gcd(D, H)` and `q ^ k ∣ H`, then `q ^ (k+1) ∣ D`. -/
theorem lift_dvd (D H q : ℕ) (hq : q ∣ D / Nat.gcd D H) :
    ∀ k : ℕ, q ^ k ∣ H → q ^ (k + 1) ∣ D
  | 0, _ => by
    rw [zero_add, pow_one]
    exact dvd_trans hq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D H))
  | k + 1, h => by
    have h' : q ^ k ∣ H := dvd_trans (pow_dvd_pow q (Nat.le_succ k)) h
    have ih := lift_dvd D H q hq k h'
    have hg : q ^ (k + 1) ∣ Nat.gcd D H := Nat.dvd_gcd ih h
    have hD : D / Nat.gcd D H * Nat.gcd D H = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D H)
    have key : q * q ^ (k + 1) ∣ D / Nat.gcd D H * Nat.gcd D H := Nat.mul_dvd_mul hq hg
    rw [hD] at key
    rw [pow_succ, mul_comm]
    exact key

theorem pow_bound (q j0 : ℕ) (hq : 3 ≤ q) (hj0 : 1 ≤ j0)
    (hbase : (j0 + 1) ^ 2 * q ^ 2 ≤ q ^ (j0 + 1)) :
    ∀ j, j0 ≤ j → (j + 1) ^ 2 * q ^ 2 ≤ q ^ (j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hbase
  | succ j hj ih =>
    have hj1 : 1 ≤ j := le_trans hj0 hj
    have h1 : (j + 1 + 1) ^ 2 ≤ 3 * (j + 1) ^ 2 := by nlinarith
    calc (j + 1 + 1) ^ 2 * q ^ 2 ≤ 3 * (j + 1) ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ h1
      _ = 3 * ((j + 1) ^ 2 * q ^ 2) := by ring
      _ ≤ q * q ^ (j + 1) := Nat.mul_le_mul hq ih
      _ = q ^ (j + 1 + 1) := by ring

/-- An odd prime `q ≤ n` that divides `D / gcd(D, n!/2)` satisfies `n < 2q`, apart from four
explicit small configurations. -/
theorem small_prime (n D q : ℕ) (hD0 : 0 < D) (hD : D < (n + 1) ^ 2)
    (hq : q.Prime) (hodd : ¬ 2 ∣ q)
    (hqa : q ∣ D / Nat.gcd D (n.factorial / 2))
    (e1 : ¬ (6 ≤ n ∧ n < 9 ∧ 27 ∣ D)) (e2 : ¬ (9 ≤ n ∧ n < 12 ∧ 81 ∣ D))
    (e3 : ¬ (10 ≤ n ∧ n < 15 ∧ 125 ∣ D)) (e4 : ¬ (14 ≤ n ∧ n < 21 ∧ 343 ∣ D)) :
    n < 2 * q := by
  by_contra hcon
  have h2q : 2 * q ≤ n := by omega
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    rcases Nat.lt_or_ge q 3 with h | h
    · exact absurd ⟨1, by omega⟩ hodd
    · exact h
  have hqpos : 0 < q := by omega
  obtain ⟨j, hjdef⟩ : ∃ j, j = n / q := ⟨_, rfl⟩
  have hj1 : j * q ≤ n := by rw [hjdef]; exact Nat.div_mul_le_self n q
  have hj2 : n < (j + 1) * q := by
    rw [hjdef, mul_comm]; exact Nat.lt_mul_div_succ n hqpos
  have hjge : 2 ≤ j := by rw [hjdef]; exact (Nat.le_div_iff_mul_le hqpos).mpr h2q
  have hH : q ^ j ∣ n.factorial / 2 := pow_dvd_half q j n hqpos hodd (by omega) hj1
  have hpow : q ^ (j + 1) ∣ D := lift_dvd D _ q hqa j hH
  have hle : q ^ (j + 1) ≤ D := Nat.le_of_dvd hD0 hpow
  have hlt : q ^ (j + 1) < (j + 1) ^ 2 * q ^ 2 := by
    have h1 : (n + 1) ^ 2 ≤ ((j + 1) * q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [mul_pow] at h1
    omega
  rcases Nat.lt_or_ge j 4 with hj4 | hj4
  · interval_cases j
    · -- j = 2
      rcases Nat.lt_or_ge q 9 with hq9 | hq9
      · interval_cases q
        · exact e1 ⟨by omega, by omega, by simpa using hpow⟩
        · exact absurd ⟨2, by norm_num⟩ hodd
        · exact e3 ⟨by omega, by omega, by simpa using hpow⟩
        · exact absurd ⟨3, by norm_num⟩ hodd
        · exact e4 ⟨by omega, by omega, by simpa using hpow⟩
        · exact absurd ⟨4, by norm_num⟩ hodd
      · have h9 : 9 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq9
        have e : q ^ (2 + 1) = q * q ^ 2 := by ring
        rw [e] at hlt
        norm_num at hlt
        omega
    · -- j = 3
      rcases Nat.lt_or_ge q 4 with hq4 | hq4
      · have h3 : q = 3 := by omega
        subst h3
        exact e2 ⟨by omega, by omega, by simpa using hpow⟩
      · have h16 : 16 * q ^ 2 ≤ q ^ 2 * q ^ 2 := by
          have : 16 ≤ q ^ 2 := by nlinarith
          exact Nat.mul_le_mul_right _ this
        have e : q ^ (3 + 1) = q ^ 2 * q ^ 2 := by ring
        rw [e] at hlt
        norm_num at hlt
        omega
  · have h27 : 3 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
    have hbase : (4 + 1) ^ 2 * q ^ 2 ≤ q ^ (4 + 1) := by
      calc (4 + 1) ^ 2 * q ^ 2 ≤ q ^ 3 * q ^ 2 := Nat.mul_le_mul_right _ (le_trans (by norm_num) h27)
        _ = q ^ (4 + 1) := by ring
    exact absurd (pow_bound q 4 hq3 (by norm_num) hbase j hj4) (not_le.mpr hlt)

/-- **Main arithmetic theorem.** Let `0 < D < (n+1)²`, `D ≠ 27`, and suppose `2` does not divide
`a = D / gcd(D, n!/2)`.  Apart from four explicit small configurations, `a` is `1` or a prime. -/
theorem one_or_prime (n D : ℕ) (hn : 3 ≤ n) (hD0 : 0 < D) (hD : D < (n + 1) ^ 2)
    (h27 : D ≠ 27) (h2 : ¬ 2 ∣ D / Nat.gcd D (n.factorial / 2))
    (e1 : ¬ (6 ≤ n ∧ n < 9 ∧ 27 ∣ D)) (e2 : ¬ (9 ≤ n ∧ n < 12 ∧ 81 ∣ D))
    (e3 : ¬ (10 ≤ n ∧ n < 15 ∧ 125 ∣ D)) (e4 : ¬ (14 ≤ n ∧ n < 21 ∧ 343 ∣ D)) :
    D / Nat.gcd D (n.factorial / 2) = 1 ∨ (D / Nat.gcd D (n.factorial / 2)).Prime := by
  obtain ⟨a, ha⟩ : ∃ a, a = D / Nat.gcd D (n.factorial / 2) := ⟨_, rfl⟩
  rw [← ha] at h2 ⊢
  have haD : a ∣ D := by rw [ha]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hag : a * Nat.gcd D (n.factorial / 2) = D := by
    rw [ha]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have oddOf : ∀ q : ℕ, q.Prime → q ∣ a → ¬ 2 ∣ q := by
    intro q hq hqa h
    have e : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    rw [← e] at hqa
    exact h2 hqa
  have halfOf : ∀ q : ℕ, q.Prime → q ≤ n → q ∣ a → q ∣ n.factorial / 2 := by
    intro q hq hqn hqa
    have := pow_dvd_half q 1 n hq.pos (oddOf q hq hqa) (by omega) (by omega)
    simpa using this
  have small : ∀ q : ℕ, q.Prime → q ≤ n → q ∣ a → n < 2 * q ∧ q * q ∣ D := by
    intro q hq hqn hqa
    have hH := halfOf q hq hqn hqa
    rw [ha] at hqa
    refine ⟨small_prime n D q hD0 hD hq (oddOf q hq (by rw [ha]; exact hqa)) hqa e1 e2 e3 e4, ?_⟩
    have := lift_dvd D _ q hqa 1 (by simpa using hH)
    simpa [pow_two] using this
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  right
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  suffices h : a = p by rw [h]; exact hp
  obtain ⟨a', ha'⟩ := hpa
  suffices h : a' = 1 by rw [ha', h, mul_one]
  by_contra hne
  obtain ⟨q, hq, hqa'⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := ⟨a', ha'⟩
  have hqa : q ∣ a := by rw [ha']; exact Dvd.dvd.mul_left hqa' p
  have hpqa : p * q ∣ a := by rw [ha']; exact Nat.mul_dvd_mul_left p hqa'
  have hpD : p ∣ D := dvd_trans hpa haD
  rcases Nat.lt_or_ge n p with hpn | hpn
  · -- a prime above `n`
    rcases Nat.lt_or_ge n q with hqn | hqn
    · have h1 : (n + 1) * (n + 1) ≤ p * q := Nat.mul_le_mul hpn hqn
      have h3 := Nat.le_of_dvd hD0 (dvd_trans hpqa haD)
      nlinarith
    · obtain ⟨hq2, hqq⟩ := small q hq hqn hqa
      have hcop : Nat.Coprime (q * q) p := by
        have h1 : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (by omega)
        exact Nat.Coprime.mul_left h1 h1
      have h3 := Nat.le_of_dvd hD0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hqq hpD)
      have h4 : (n + 1) * (n + 1) ≤ (2 * q) * (2 * q) := Nat.mul_le_mul (by omega) (by omega)
      have h5 : q * q * (n + 1) ≤ q * q * p := Nat.mul_le_mul_left _ hpn
      nlinarith
  · -- all prime factors of `a` are at most `n`
    obtain ⟨hp2, hpp⟩ := small p hp hpn hpa
    obtain ⟨k, hk⟩ := hpp
    have hk4 : k < 4 := by
      have h1 : (n + 1) * (n + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
      have h2' : p * p * k < p * p * 4 := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h2'
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · exact absurd ⟨1, by omega⟩ (oddOf p hp hpa)
      · exact h
    by_cases hqp : q = p
    · -- `p² ∣ a` forces `p³ ∣ D`, hence `D = 27`
      rw [hqp] at hpqa
      have hg : p ∣ Nat.gcd D (n.factorial / 2) := Nat.dvd_gcd hpD (halfOf p hp hpn hpa)
      have h3 : p * p * p ∣ a * Nat.gcd D (n.factorial / 2) := Nat.mul_dvd_mul hpqa hg
      rw [hag, hk] at h3
      have hpk : p ∣ k := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hp.pos) h3
      have hple := Nat.le_of_dvd hk0 hpk
      have hp_eq : p = 3 := by omega
      have hk_eq : k = 3 := by omega
      rw [hp_eq, hk_eq] at hk
      exact h27 (by omega)
    · -- another prime `q ∣ a` must divide `k ≤ 3`
      have hqD : q ∣ p * p * k := by rw [← hk]; exact dvd_trans hqa haD
      have hqk : q ∣ k := by
        rcases (Nat.Prime.dvd_mul hq).mp hqD with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h' | h' <;>
            exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h') hqp
        · exact h
      have hqle := Nat.le_of_dvd hk0 hqk
      have hq2 := hq.two_le
      have hq3 : q = 3 := by
        rcases Nat.lt_or_ge q 3 with h | h
        · exact absurd ⟨1, by omega⟩ (oddOf q hq hqa)
        · omega
      have hk3 : k = 3 := by omega
      rw [hq3] at hqa hqp
      obtain ⟨-, h33⟩ := small 3 (by rw [← hq3]; exact hq) (by omega) hqa
      rw [hk, hk3] at h33
      have h3pp : 3 ∣ p * p := by
        have h' : 3 * 3 ∣ 3 * (p * p) := by rw [mul_comm 3 (p * p)]; exact h33
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
      have h3p : 3 ∣ p := by
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3pp with h | h <;> exact h
      exact hqp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p)

/-! ### The three quadratic families -/

/-- **A363102** (arithmetic form): `(n² - 2) / gcd(n² - 2, n!/2)` is `1` or a prime. -/
theorem arith_a363102 (n : ℕ) (hn : 3 ≤ n) :
    (n * n - 2) / Nat.gcd (n * n - 2) (n.factorial / 2) = 1 ∨
      ((n * n - 2) / Nat.gcd (n * n - 2) (n.factorial / 2)).Prime := by
  have hnn : 9 ≤ n * n := Nat.mul_le_mul hn hn
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  refine one_or_prime n (n * n - 2) hn (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · -- D ≠ 27
    intro h
    rcases Nat.lt_or_ge n 6 with h6 | h6
    · have : n * n ≤ 5 * 5 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have : 6 * 6 ≤ n * n := Nat.mul_le_mul h6 h6
      omega
  · -- 2 does not survive
    intro h
    have h2D : 2 ^ (0 + 1) ∣ n * n - 2 := lift_dvd _ _ 2 h 0 (by simp)
    rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
    · have hc2 : 2 ≤ c := by omega
      have e : n * n = 4 * (c * c) := by rw [hc]; ring
      have h4 : (4 : ℕ) ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
      obtain ⟨k, hk⟩ := h4
      have hH : 2 ^ 1 ∣ n.factorial / 2 := by
        have : n.factorial / 2 = 2 * k := by rw [hk]; omega
        rw [this]; exact ⟨k, by ring⟩
      have h4D : 2 ^ (1 + 1) ∣ n * n - 2 := lift_dvd _ _ 2 h 1 hH
      have hcc : 4 ≤ c * c := Nat.mul_le_mul hc2 hc2
      norm_num at h4D
      omega
    · have e : n * n = 4 * (c * c + c) + 1 := by rw [hc]; ring
      norm_num at h2D
      omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega

/-- **A362086** (arithmetic form): for `n ≠ 5`, `(n² + n - 3) / gcd(n² + n - 3, n!/2)` is `1` or a prime. -/
theorem arith_a362086 (n : ℕ) (hn : 3 ≤ n) (h5 : n ≠ 5) :
    (n * n + n - 3) / Nat.gcd (n * n + n - 3) (n.factorial / 2) = 1 ∨
      ((n * n + n - 3) / Nat.gcd (n * n + n - 3) (n.factorial / 2)).Prime := by
  have hnn : 9 ≤ n * n := Nat.mul_le_mul hn hn
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  refine one_or_prime n (n * n + n - 3) hn (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    rcases Nat.lt_or_ge n 5 with h6 | h6
    · have : n * n ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have : 6 * 6 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      omega
  · intro h
    have h2D : 2 ^ (0 + 1) ∣ n * n + n - 3 := lift_dvd _ _ 2 h 0 (by simp)
    rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
    · have e : n * n + n = 2 * (c * (2 * c + 1)) := by rw [hc]; ring
      norm_num at h2D
      omega
    · have e : n * n + n = 2 * ((2 * c + 1) * (c + 1)) := by rw [hc]; ring
      norm_num at h2D
      omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega

/-- **A356247** (arithmetic form, Cloitre's theorem): `(n² - n - 1) / gcd(n² - n - 1, n!/2)` is `1` or a prime. -/
theorem arith_a356247 (n : ℕ) (hn : 3 ≤ n) :
    (n * n - n - 1) / Nat.gcd (n * n - n - 1) (n.factorial / 2) = 1 ∨
      ((n * n - n - 1) / Nat.gcd (n * n - n - 1) (n.factorial / 2)).Prime := by
  have hnn : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  refine one_or_prime n (n * n - n - 1) hn (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    rcases Nat.lt_or_ge n 6 with h6 | h6
    · have : n * n ≤ 5 * n := Nat.mul_le_mul_right n (by omega)
      omega
    · have : 6 * n ≤ n * n := Nat.mul_le_mul_right n h6
      omega
  · intro h
    have h2D : 2 ^ (0 + 1) ∣ n * n - n - 1 := lift_dvd _ _ 2 h 0 (by simp)
    rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
    · have e : n * n = 4 * (c * c) := by rw [hc]; ring
      norm_num at h2D
      omega
    · have e : n * n = 4 * (c * c + c) + 1 := by rw [hc]; ring
      norm_num at h2D
      omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega

/-- **A363102, Conjecture 1.** For `n = m + 2 ≥ 3` the denominator of
`1/(2 - 3/(3 - ⋯ ((n-1) - n/(-2))))` is `1` or a prime. -/
theorem a363102 (m : ℕ) (hm : 1 ≤ m) (h : Good m ((-2 : ℤ) : ℚ)) :
    (1 / inner m ((-2 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-2 : ℤ) : ℚ)).den.Prime := by
  have h9 : 3 * 3 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hden : den m (-2) = -(((m + 2) * (m + 2) - 2 : ℕ) : ℤ) := by
    rw [den_eq, Nat.cast_sub (by omega)]; push_cast; ring
  have hD : den m (-2) ≠ 0 := by
    rw [hden, neg_ne_zero]; exact_mod_cast (by omega : (m + 2) * (m + 2) - 2 ≠ 0)
  rw [cf_den m _ h hD, hden, Int.natAbs_neg, Int.natAbs_natCast, Int.neg_gcd,
    Int.gcd_natCast_natCast]
  exact arith_a363102 (m + 2) (by omega)

/-- **A362086.** For `n = m + 2 ≥ 3`, `n ≠ 5`, the denominator of
`1/(2 - 3/(3 - ⋯ ((n-1) - n/(-3))))` is `1` or a prime. -/
theorem a362086 (m : ℕ) (hm : 1 ≤ m) (h5 : m + 2 ≠ 5) (h : Good m ((-3 : ℤ) : ℚ)) :
    (1 / inner m ((-3 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-3 : ℤ) : ℚ)).den.Prime := by
  have h9 : 3 * 3 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hden : den m (-3) = -(((m + 2) * (m + 2) + (m + 2) - 3 : ℕ) : ℤ) := by
    rw [den_eq, Nat.cast_sub (by omega)]; push_cast; ring
  have hD : den m (-3) ≠ 0 := by
    rw [hden, neg_ne_zero]; exact_mod_cast (by omega : (m + 2) * (m + 2) + (m + 2) - 3 ≠ 0)
  rw [cf_den m _ h hD, hden, Int.natAbs_neg, Int.natAbs_natCast, Int.neg_gcd,
    Int.gcd_natCast_natCast]
  exact arith_a362086 (m + 2) (by omega) h5

/-- **A356247, Conjecture 1** (Cloitre). For `n = m + 2 ≥ 3` the denominator of
`1/(2 - 3/(3 - ⋯ ((n-1) - n/(-1))))` is `1` or a prime. -/
theorem a356247 (m : ℕ) (hm : 1 ≤ m) (h : Good m ((-1 : ℤ) : ℚ)) :
    (1 / inner m ((-1 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-1 : ℤ) : ℚ)).den.Prime := by
  have h9 : 3 * (m + 2) ≤ (m + 2) * (m + 2) := Nat.mul_le_mul_right _ (by omega)
  have hden : den m (-1) = -(((m + 2) * (m + 2) - (m + 2) - 1 : ℕ) : ℤ) := by
    rw [den_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hD : den m (-1) ≠ 0 := by
    rw [hden, neg_ne_zero]; exact_mod_cast (by omega : (m + 2) * (m + 2) - (m + 2) - 1 ≠ 0)
  rw [cf_den m _ h hD, hden, Int.natAbs_neg, Int.natAbs_natCast, Int.neg_gcd,
    Int.gcd_natCast_natCast]
  exact arith_a356247 (m + 2) (by omega)

/-! ### The nested expression is always defined for the four families -/

/-- A tail that is negative, or larger than `n(n-2)/(n-1)`, never produces a division by zero. -/
theorem good_of (m : ℕ) : ∀ t : ℚ, (t < 0 ∨ ((m : ℚ) + 2) * m / ((m : ℚ) + 1) < t) → Good m t := by
  induction m with
  | zero => intro t _; trivial
  | succ m ih =>
    intro t ht
    have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    have hstep : ((m : ℚ) + 2) * m / ((m : ℚ) + 1) < ((m : ℚ) + 2) - ((m : ℚ) + 3) / t := by
      have hbase : ((m : ℚ) + 2) * m / ((m : ℚ) + 1) < (m : ℚ) + 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      rcases ht with ht | ht
      · have h1 : ((m : ℚ) + 3) / t < 0 := div_neg_of_pos_of_neg (by positivity) ht
        linarith
      · push_cast at ht
        have hpos : (0 : ℚ) < ((m : ℚ) + 1 + 2) * ((m : ℚ) + 1) / ((m : ℚ) + 1 + 1) := by positivity
        have ht0 : 0 < t := lt_trans hpos ht
        have h1 : ((m : ℚ) + 1 + 2) * ((m : ℚ) + 1) < t * ((m : ℚ) + 1 + 1) :=
          (div_lt_iff₀ (by positivity)).mp ht
        have key : ((m : ℚ) + 2) - ((m : ℚ) + 3) / t - ((m : ℚ) + 2) * m / ((m : ℚ) + 1)
            = (t * ((m : ℚ) + 2) - ((m : ℚ) + 3) * ((m : ℚ) + 1)) / (t * ((m : ℚ) + 1)) := by
          field_simp
          ring
        have hnum : 0 < t * ((m : ℚ) + 2) - ((m : ℚ) + 3) * ((m : ℚ) + 1) := by linarith
        have hq : 0 < (t * ((m : ℚ) + 2) - ((m : ℚ) + 3) * ((m : ℚ) + 1)) / (t * ((m : ℚ) + 1)) :=
          div_pos hnum (by positivity)
        linarith
    refine ⟨?_, ih _ (Or.inr hstep)⟩
    rcases ht with ht | ht
    · exact ne_of_lt ht
    · push_cast at ht
      have hpos : (0 : ℚ) < ((m : ℚ) + 1 + 2) * ((m : ℚ) + 1) / ((m : ℚ) + 1 + 1) := by positivity
      exact ne_of_gt (lt_trans hpos ht)

theorem good_neg (m : ℕ) (t : ℤ) (ht : t < 0) : Good m (t : ℚ) :=
  good_of m _ (Or.inl (by exact_mod_cast ht))

theorem good_a356360 (m : ℕ) : Good m (((m : ℤ) + 3 : ℤ) : ℚ) := by
  apply good_of m _ (Or.inr _)
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith

/-! ### Unconditional statements -/

/-- **A356360.** For `n = m + 2 ≥ 3` the denominator of `1/(2 - 3/(3 - ⋯ ((n-1) - n/(n+1))))`
is `2n - 1` if `2n - 1` is prime, `3` if `n = 5`, and `1` otherwise. -/
theorem A356360 (m : ℕ) (hm : 1 ≤ m) :
    (1 / inner m (((m : ℤ) + 3 : ℤ) : ℚ)).den =
      if (2 * (m + 2) - 1).Prime then 2 * (m + 2) - 1 else if m + 2 = 5 then 3 else 1 :=
  a356360 m hm (good_a356360 m)

/-- **A363102, Conjecture 1.** Every term is `1` or a prime. -/
theorem A363102 (m : ℕ) (hm : 1 ≤ m) :
    (1 / inner m ((-2 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-2 : ℤ) : ℚ)).den.Prime :=
  a363102 m hm (good_neg m (-2) (by norm_num))

/-- **A362086.** Every term other than the one at `n = 5` is `1` or a prime. -/
theorem A362086 (m : ℕ) (hm : 1 ≤ m) (h5 : m + 2 ≠ 5) :
    (1 / inner m ((-3 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-3 : ℤ) : ℚ)).den.Prime :=
  a362086 m hm h5 (good_neg m (-3) (by norm_num))

/-- **A356247, Conjecture 1** (Cloitre's theorem). Every term is `1` or a prime. -/
theorem A356247 (m : ℕ) (hm : 1 ≤ m) :
    (1 / inner m ((-1 : ℤ) : ℚ)).den = 1 ∨ (1 / inner m ((-1 : ℤ) : ℚ)).den.Prime :=
  a356247 m hm (good_neg m (-1) (by norm_num))

/-! ### A363102, Conjecture 2: how often a prime occurs -/

/-- The facts about small primes from `one_or_prime`, as a separate statement. -/
theorem small_facts (n D : ℕ) (hn : 3 ≤ n) (hD0 : 0 < D) (hD : D < (n + 1) ^ 2)
    (h2 : ¬ 2 ∣ D / Nat.gcd D (n.factorial / 2))
    (e1 : ¬ (6 ≤ n ∧ n < 9 ∧ 27 ∣ D)) (e2 : ¬ (9 ≤ n ∧ n < 12 ∧ 81 ∣ D))
    (e3 : ¬ (10 ≤ n ∧ n < 15 ∧ 125 ∣ D)) (e4 : ¬ (14 ≤ n ∧ n < 21 ∧ 343 ∣ D))
    (q : ℕ) (hq : q.Prime) (hqn : q ≤ n) (hqa : q ∣ D / Nat.gcd D (n.factorial / 2)) :
    n < 2 * q ∧ q * q ∣ D := by
  have hodd : ¬ 2 ∣ q := by
    intro h
    have e : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h
    rw [← e] at hqa
    exact h2 hqa
  refine ⟨small_prime n D q hD0 hD hq hodd hqa e1 e2 e3 e4, ?_⟩
  have hH : q ^ 1 ∣ n.factorial / 2 := pow_dvd_half q 1 n hq.pos hodd (by omega) (by omega)
  have := lift_dvd D _ q hqa 1 hH
  simpa [pow_two] using this

/-- `p²` does not divide `n!` when `p ≤ n < 2p`. -/
theorem sq_not_dvd_factorial (p : ℕ) (hp : p.Prime) :
    ∀ n, p ≤ n → n < 2 * p → ¬ p * p ∣ n.factorial := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _ h
    have h1 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred hp.pos.ne'
    rw [← h1] at h
    have h2 : p ∣ (p - 1).factorial := Nat.dvd_of_mul_dvd_mul_left hp.pos h
    have h3 := prime_le_of_dvd_factorial hp _ h2
    have h4 := hp.two_le
    omega
  | succ n hn ih =>
    intro hlt h
    rw [Nat.factorial_succ] at h
    have hnd : ¬ p ∣ n + 1 := by
      rintro ⟨c, hc⟩
      rcases Nat.lt_or_ge c 2 with h1 | h1
      · rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc; omega
        · have hc1 : c = 1 := by omega
          rw [hc1, mul_one] at hc
          omega
      · have : p * 2 ≤ p * c := Nat.mul_le_mul_left p h1
        omega
    have hcop : Nat.Coprime (p * p) (n + 1) := by
      have h1 : Nat.Coprime p (n + 1) := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
      exact Nat.Coprime.mul_left h1 h1
    exact ih (by omega) (hcop.dvd_of_dvd_mul_left h)

/-- The terms of A363102 in arithmetic form. -/
def aSeq (n : ℕ) : ℕ := (n * n - 2) / Nat.gcd (n * n - 2) (n.factorial / 2)

theorem facts_a363102 (n : ℕ) (hn : 3 ≤ n) :
    0 < n * n - 2 ∧ n * n - 2 < (n + 1) ^ 2 ∧
      ¬ 2 ∣ (n * n - 2) / Nat.gcd (n * n - 2) (n.factorial / 2) ∧
      ¬ (6 ≤ n ∧ n < 9 ∧ 27 ∣ n * n - 2) ∧ ¬ (9 ≤ n ∧ n < 12 ∧ 81 ∣ n * n - 2) ∧
      ¬ (10 ≤ n ∧ n < 15 ∧ 125 ∣ n * n - 2) ∧ ¬ (14 ≤ n ∧ n < 21 ∧ 343 ∣ n * n - 2) := by
  have hnn : 9 ≤ n * n := Nat.mul_le_mul hn hn
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2D : 2 ^ (0 + 1) ∣ n * n - 2 := lift_dvd _ _ 2 h 0 (by simp)
    rcases Nat.even_or_odd' n with ⟨c, hc | hc⟩
    · have hc2 : 2 ≤ c := by omega
      have e : n * n = 4 * (c * c) := by rw [hc]; ring
      have h4 : (4 : ℕ) ∣ n.factorial := Nat.dvd_factorial (by norm_num) (by omega)
      obtain ⟨k, hk⟩ := h4
      have hH : 2 ^ 1 ∣ n.factorial / 2 := by
        have : n.factorial / 2 = 2 * k := by rw [hk]; omega
        rw [this]; exact ⟨k, by ring⟩
      have h4D : 2 ^ (1 + 1) ∣ n * n - 2 := lift_dvd _ _ 2 h 1 hH
      have hcc : 4 ≤ c * c := Nat.mul_le_mul hc2 hc2
      norm_num at h4D
      omega
    · have e : n * n = 4 * (c * c + c) + 1 := by rw [hc]; ring
      norm_num at h2D
      omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega
  · rintro ⟨h1, h2, h3⟩; interval_cases n <;> omega

/-- A prime occurs at `n` exactly when it exceeds `n` and divides `n² - 2`, or `n² - 2 = 2p²`. -/
theorem occ_iff (n p : ℕ) (hn : 3 ≤ n) (hp : p.Prime) :
    aSeq n = p ↔ (n < p ∧ p ∣ n * n - 2) ∨ n * n - 2 = 2 * (p * p) := by
  obtain ⟨hD0, hD, h2, e1, e2, e3, e4⟩ := facts_a363102 n hn
  have hnn : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
  have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have hag : aSeq n * Nat.gcd (n * n - 2) (n.factorial / 2) = n * n - 2 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have haD : aSeq n ∣ n * n - 2 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hone : aSeq n = 1 ∨ (aSeq n).Prime := arith_a363102 n hn
  have hp2 := hp.two_le
  -- once `p ∣ aSeq n`, the two are equal
  have conclude : p ∣ aSeq n → aSeq n = p := by
    intro hpa
    rcases hone with h1 | h1
    · rw [h1] at hpa
      have := Nat.le_of_dvd Nat.one_pos hpa
      omega
    · exact ((Nat.prime_dvd_prime_iff_eq hp h1).mp hpa).symm
  constructor
  · intro ha
    have hpa : p ∣ aSeq n := by rw [ha]
    have hpD : p ∣ n * n - 2 := dvd_trans hpa haD
    rcases Nat.lt_or_ge n p with hlt | hge
    · exact Or.inl ⟨hlt, hpD⟩
    · right
      obtain ⟨h2p, hpp⟩ := small_facts n _ hn hD0 hD h2 e1 e2 e3 e4 p hp hge hpa
      obtain ⟨k, hk⟩ := hpp
      have hD' : p * p * k < (n + 1) ^ 2 := hk ▸ hD
      have hk4 : k < 4 := by
        have h1 : (n + 1) * (n + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul (by omega) (by omega)
        have h2' : p * p * k < p * p * 4 := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left h2'
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk; omega
        · exact h
      interval_cases k
      · exfalso
        rcases Nat.lt_or_ge p n with h | h
        · have h5 : (p + 1) * (p + 1) ≤ n * n := Nat.mul_le_mul h h
          have e : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by ring
          omega
        · have h5 : p = n := by omega
          rw [h5] at hk
          omega
      · rw [hk]; ring
      · exfalso
        have hm : (n * n) % 3 = ((n % 3) * (n % 3)) % 3 := Nat.mul_mod n n 3
        have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases h3 with h | h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
  · rintro (⟨hlt, hpD⟩ | hD2)
    · apply conclude
      have h1 : p ∣ aSeq n * Nat.gcd (n * n - 2) (n.factorial / 2) := by rw [hag]; exact hpD
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
      · exact h
      · exfalso
        have h3 : p ∣ n.factorial :=
          dvd_trans (dvd_trans h (Nat.gcd_dvd_right _ _))
            (Nat.div_dvd_of_dvd (two_dvd_factorial (by omega)))
        have := prime_le_of_dvd_factorial hp n h3
        omega
    · apply conclude
      have hpn : p ≤ n := by
        by_contra h
        have : n * n ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hn2p : n < 2 * p := by
        by_contra h
        have h4 : (2 * p) * (2 * p) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
        have h5 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have e : (2 * p) * (2 * p) = 4 * (p * p) := by ring
        omega
      by_contra hnot
      have hcop : Nat.Coprime (p * p) (aSeq n) := by
        have h1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnot
        exact Nat.Coprime.mul_left h1 h1
      have hppD : p * p ∣ aSeq n * Nat.gcd (n * n - 2) (n.factorial / 2) := by
        rw [hag, hD2]; exact ⟨2, by ring⟩
      have hg : p * p ∣ Nat.gcd (n * n - 2) (n.factorial / 2) := hcop.dvd_of_dvd_mul_left hppD
      have hf : p * p ∣ n.factorial :=
        dvd_trans (dvd_trans hg (Nat.gcd_dvd_right _ _))
          (Nat.div_dvd_of_dvd (two_dvd_factorial (by omega)))
      exact sq_not_dvd_factorial p hp n hpn hn2p hf

theorem small_root_impossible (p r : ℕ) (hp3 : 3 ≤ p) (hr : r < 3)
    (h : (p : ℤ) ∣ (r : ℤ) * r - 2) : False := by
  have h1 : p ∣ ((r : ℤ) * r - 2).natAbs := Int.natCast_dvd.mp h
  have h2 : 0 < ((r : ℤ) * r - 2).natAbs ∧ ((r : ℤ) * r - 2).natAbs ≤ 2 := by
    interval_cases r <;> decide
  have := Nat.le_of_dvd h2.1 h1
  omega

theorem dvd_to_nat (p r : ℕ) (hr : 3 ≤ r) (h : (p : ℤ) ∣ (r : ℤ) * r - 2) : p ∣ r * r - 2 := by
  have h9 : 3 * 3 ≤ r * r := Nat.mul_le_mul hr hr
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_sub (by omega)]
  push_cast
  exact h

theorem int_of_dvd (p n : ℕ) (hn : 3 ≤ n) (c : ℕ) (hc : n * n - 2 = p * c) :
    (n : ℤ) * n - 2 = p * c := by
  have h9 : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
  have h : ((n * n - 2 : ℕ) : ℤ) = ((p * c : ℕ) : ℤ) := by rw [hc]
  rw [Nat.cast_sub (by omega)] at h
  push_cast at h
  linarith

/-- If `n < p` is a square root of `2` modulo `p`, so is `p - n`, and both are at least `3`. -/
theorem root_mirror (p n : ℕ) (hp : p.Prime) (hn : 3 ≤ n) (hlt : n < p) (hd : p ∣ n * n - 2) :
    3 ≤ p - n ∧ p - n ≠ n ∧ p ∣ (p - n) * (p - n) - 2 := by
  obtain ⟨r, hr⟩ : ∃ r, p = n + r := ⟨p - n, by omega⟩
  have hrr : p - n = r := by omega
  rw [hrr]
  obtain ⟨c, hc⟩ := hd
  have hcZ := int_of_dvd p n hn c hc
  have hpZ : (p : ℤ) = n + r := by exact_mod_cast hr
  have hdvdZ : (p : ℤ) ∣ (r : ℤ) * r - 2 :=
    ⟨(p : ℤ) - 2 * n + c, by linear_combination hcZ - ((r : ℤ) + p - n) * hpZ⟩
  have hr3 : 3 ≤ r := by
    by_contra h
    exact small_root_impossible p r (by omega) (by omega) hdvdZ
  refine ⟨hr3, ?_, dvd_to_nat p r hr3 hdvdZ⟩
  intro h
  have h2 : 2 ∣ p := ⟨n, by omega⟩
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  omega

/-- Two different square roots of `2` modulo `p` below `p` add up to `p`. -/
theorem root_pair (p n1 n2 : ℕ) (hp : p.Prime) (h12 : n1 < n2) (h2p : n2 < p)
    (hd1 : p ∣ n1 * n1 - 2) (hd2 : p ∣ n2 * n2 - 2) (h1 : 2 ≤ n1 * n1) : n1 + n2 = p := by
  have hle : n1 * n1 ≤ n2 * n2 := Nat.mul_le_mul h12.le h12.le
  have hsub : n2 * n2 - 2 - (n1 * n1 - 2) = (n2 + n1) * (n2 - n1) := by
    have := Nat.mul_self_sub_mul_self_eq n2 n1
    omega
  have hd : p ∣ (n2 + n1) * (n2 - n1) := by rw [← hsub]; exact Nat.dvd_sub hd2 hd1
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · obtain ⟨c, hc⟩ := h
    rcases Nat.lt_or_ge c 2 with h' | h'
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, mul_zero] at hc; omega
      · have hc1 : c = 1 := by omega
        rw [hc1, mul_one] at hc
        omega
    · have : p * 2 ≤ p * c := Nat.mul_le_mul_left p h'
      omega
  · have := Nat.le_of_dvd (by omega) h
    omega

/-- **A363102, Conjecture 2.** If a prime `p` occurs in the sequence, there is `s` with
`3 ≤ s < p`, `3 ≤ p - s` and `s ≠ p - s` such that `p` occurs exactly at `n = s`, at `n = p - s`,
and at those `n` with `n² - 2 = 2p²`.  By `pell_unique` there is at most one such `n`,
so `p` occurs exactly two or three times. -/
theorem A363102_occurrences (p n0 : ℕ) (hp : p.Prime) (h0 : 3 ≤ n0) (ha : aSeq n0 = p) :
    ∃ s, 3 ≤ s ∧ s < p ∧ 3 ≤ p - s ∧ s ≠ p - s ∧
      ∀ n, 3 ≤ n → (aSeq n = p ↔ n = s ∨ n = p - s ∨ n * n - 2 = 2 * (p * p)) := by
  have hroot : ∃ s, 3 ≤ s ∧ s < p ∧ p ∣ s * s - 2 := by
    rcases (occ_iff n0 p h0 hp).mp ha with ⟨hlt, hd⟩ | hD2
    · exact ⟨n0, h0, hlt, hd⟩
    · have hp2 := hp.two_le
      have h00 : 3 * 3 ≤ n0 * n0 := Nat.mul_le_mul h0 h0
      have hpn : p ≤ n0 := by
        by_contra h
        have : n0 * n0 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hn2p : n0 < 2 * p := by
        by_contra h
        have h4 : (2 * p) * (2 * p) ≤ n0 * n0 := Nat.mul_le_mul (by omega) (by omega)
        have h5 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
        have e : (2 * p) * (2 * p) = 4 * (p * p) := by ring
        omega
      have hp3 : 3 ≤ p := by
        rcases Nat.lt_or_ge p 3 with h | h
        · have hp_eq : p = 2 := by omega
          rw [hp_eq] at hD2 hn2p
          have h3 : n0 = 3 := by omega
          rw [h3] at hD2
          norm_num at hD2
        · exact h
      obtain ⟨s, hs⟩ : ∃ s, n0 = p + s := ⟨n0 - p, by omega⟩
      have hZ : (n0 : ℤ) * n0 - 2 = p * (2 * p) := by
        have := int_of_dvd p n0 h0 (2 * p) (by rw [hD2]; ring)
        exact_mod_cast this
      have hn0Z : (n0 : ℤ) = p + s := by exact_mod_cast hs
      have hdvdZ : (p : ℤ) ∣ (s : ℤ) * s - 2 :=
        ⟨3 * (p : ℤ) - 2 * n0, by linear_combination hZ - ((s : ℤ) + n0 - p) * hn0Z⟩
      have hs3 : 3 ≤ s := by
        by_contra h
        exact small_root_impossible p s hp3 (by omega) hdvdZ
      exact ⟨s, hs3, by omega, dvd_to_nat p s hs3 hdvdZ⟩
  obtain ⟨s, hs3, hsp, hsd⟩ := hroot
  obtain ⟨hm3, hmne, hmd⟩ := root_mirror p s hp hs3 hsp hsd
  refine ⟨s, hs3, hsp, hm3, fun h => hmne h.symm, ?_⟩
  intro n hn
  rw [occ_iff n p hn hp]
  have h9 : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
  have hs9 : 3 * 3 ≤ s * s := Nat.mul_le_mul hs3 hs3
  constructor
  · rintro (⟨hlt, hd⟩ | h)
    · rcases Nat.lt_trichotomy n s with h | h | h
      · have := root_pair p n s hp h hsp hd hsd (by omega)
        exact Or.inr (Or.inl (by omega))
      · exact Or.inl h
      · have := root_pair p s n hp h hlt hsd hd (by omega)
        exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · rw [h]; exact Or.inl ⟨hsp, hsd⟩
    · rw [h]; exact Or.inl ⟨by omega, hmd⟩
    · exact Or.inr h

/-- At most one `n` satisfies `n² - 2 = 2p²`. -/
theorem pell_unique (p n n' : ℕ) (hn : 3 ≤ n) (hn' : 3 ≤ n')
    (h : n * n - 2 = 2 * (p * p)) (h' : n' * n' - 2 = 2 * (p * p)) : n = n' := by
  have h9 : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
  have h9' : 3 * 3 ≤ n' * n' := Nat.mul_le_mul hn' hn'
  exact Nat.mul_self_inj.mp (by omega)

/-- The arithmetic form `aSeq` is the sequence of denominators. -/
theorem aSeq_eq (m : ℕ) : (1 / inner m ((-2 : ℤ) : ℚ)).den = aSeq (m + 2) := by
  have h9 : 2 * 2 ≤ (m + 2) * (m + 2) := Nat.mul_le_mul (by omega) (by omega)
  have hden : den m (-2) = -(((m + 2) * (m + 2) - 2 : ℕ) : ℤ) := by
    rw [den_eq, Nat.cast_sub (by omega)]; push_cast; ring
  have hD : den m (-2) ≠ 0 := by
    rw [hden, neg_ne_zero]; exact_mod_cast (by omega : (m + 2) * (m + 2) - 2 ≠ 0)
  rw [cf_den m _ (good_neg m (-2) (by norm_num)) hD, hden, Int.natAbs_neg, Int.natAbs_natCast,
    Int.neg_gcd, Int.gcd_natCast_natCast]
  rfl

end BourasCF

#print axioms BourasCF.gcd_num_den
#print axioms BourasCF.cf_den
#print axioms BourasCF.one_or_prime
#print axioms BourasCF.A356360
#print axioms BourasCF.A363102
#print axioms BourasCF.A362086
#print axioms BourasCF.A356247
#print axioms BourasCF.A363102_occurrences
#print axioms BourasCF.pell_unique
#print axioms BourasCF.aSeq_eq
