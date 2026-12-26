import OMAStatements.S_oeis_a217498

-- Reduction oeis-a217498.R2 of A217498
-- Credit: @teamwong111
-- Related index-5 method for a different polynomial:
-- https://github.com/Ranbaixin/quadratic-mersenne-divisors/blob/main/PAPER.md

namespace OMA.R_oeis_a217498_R2

open OMA.S_oeis_a217498

/-
For prime p = f n, p is 1 mod 3 and 3 mod 4. A possible prime divisor
r = 2*k*p+1 of the Mersenne number must be 1 or 7 mod 8 and coprime
to 3. Thus k is 0, 5, 8 or 9 mod 12. Start with k = 5.

If 10*p+1 is prime we only need the case where 2 generates all the
nonzero squares. In both cases sieve the remaining indices simultaneously.
Test all indices through p. Exclude r dividing the smaller 2^k-1.
At each remaining prime r the order must be p times a divisor of k
strictly greater than 1. For instance, at k = 8 this leaves 2p, 4p
or 8p, and at k = 9 it leaves 3p or 9p.

The order tests remove actual prime exponents. At n = 245 the order
at k = 5 is p, and at n = 419 the order at k = 8 is p. Neither
remaining hypothesis is vacuous (examples n = 26 and n = 38).
-/

def H1 : Prop := ∀ n : ℕ, (f n).Prime → (10*f n+1).Prime →
    orderOf (2 : ZMod (10*f n+1)) = f n * 5 →
    (∀ k : ℕ, 8 ≤ k → k ≤ f n → (¬ (2*k*f n+1) ∣ 2^k-1) →
      (2*k*f n+1).Prime → ((2*k*f n+1) % 8 = 1 ∨ (2*k*f n+1) % 8 = 7) →
      ∃ d : ℕ, d ∣ k ∧ 1 < d ∧ orderOf (2 : ZMod (2*k*f n+1)) = f n*d) →
    ¬ (2^f n-1).Prime

def H2 : Prop := ∀ n : ℕ, (f n).Prime → ¬ (10*f n+1).Prime →
    (∀ k : ℕ, 8 ≤ k → k ≤ f n → (¬ (2*k*f n+1) ∣ 2^k-1) →
      (2*k*f n+1).Prime → ((2*k*f n+1) % 8 = 1 ∨ (2*k*f n+1) % 8 = 7) →
      ∃ d : ℕ, d ∣ k ∧ 1 < d ∧ orderOf (2 : ZMod (2*k*f n+1)) = f n*d) →
    ¬ (2^f n-1).Prime

lemma large (p : ℕ) (h : 27 ≤ p) : 2*p*p+2 < 2^p := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ]
    nlinarith

lemma sieve {p k r : ℕ} (hp : p.Prime) (h27 : 27 ≤ p)
    (hm : (2^p-1).Prime) (hk : 5 ≤ k) (hkp : k ≤ p)
    (hr : r.Prime) (he : r = 2*k*p+1) (hskip : ¬ r ∣ 2^k-1)
    (h8 : r % 8 = 1 ∨ r % 8 = 7) :
    ∃ d : ℕ, d ∣ k ∧ 1 < d ∧ orderOf (2 : ZMod r) = p*d := by
  have : Fact r.Prime := ⟨hr⟩
  have hr2 : 2 < r := by
    have : 2*5*27 ≤ 2*k*p := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h27
    omega
  have hn : (2 : ZMod r) ≠ 0 := by
    intro e
    have h : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using e)
    exact hr2.not_ge (Nat.le_of_dvd (by decide) h)
  have heuler := (ZMod.euler_criterion r hn).mp
    ((ZMod.exists_sq_eq_two_iff hr2.ne').mpr h8)
  rw [show r / 2 = k*p by rw [he, mul_assoc]; omega] at heuler
  have ho := orderOf_dvd_of_pow_eq_one heuler
  have hpo : p ∣ orderOf (2 : ZMod r) := by
    by_contra h
    have hv := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right ho
    have hx := orderOf_dvd_iff_pow_eq_one.mp hv
    apply hskip
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hx, Nat.cast_one, sub_self]
  obtain ⟨d, hd⟩ := hpo
  rw [hd, mul_comm k p] at ho
  have hdk := Nat.dvd_of_mul_dvd_mul_left hp.pos ho
  refine ⟨d, hdk, ?_, hd⟩
  have hdpos := Nat.pos_of_dvd_of_pos hdk (by omega)
  by_contra h
  have hd1 : d = 1 := by omega
  rw [hd1, mul_one] at hd
  have hx : (2 : ZMod r)^p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hd)
  have hdiv : r ∣ 2^p-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hx, Nat.cast_one, sub_self]
  have hs : r < 2^p-1 := by
    have hmle := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hkp)
    have := large p h27
    omega
  exact (Nat.prime_def_lt'.mp hm).2 r (by omega) hs hdiv

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217498.main := by
  intro h1 h2 n hp hm
  have h27 : 27 ≤ f n := by unfold f; omega
  have passed : ∀ k : ℕ, 8 ≤ k → k ≤ f n → (¬ (2*k*f n+1) ∣ 2^k-1) →
      (2*k*f n+1).Prime → ((2*k*f n+1) % 8 = 1 ∨ (2*k*f n+1) % 8 = 7) →
      ∃ d : ℕ, d ∣ k ∧ 1 < d ∧ orderOf (2 : ZMod (2*k*f n+1)) = f n*d := by
    intro k hk hk' hskip hr h8
    exact sieve hp h27 hm (by omega) hk' hr rfl hskip h8
  by_cases hg : (10*f n+1).Prime
  · have hf : f n % 4 = 3 := by
      have he := Nat.even_iff.mp (Nat.even_mul_succ_self n)
      rw [show n * (n+1) = n^2+n by ring] at he
      unfold f
      omega
    obtain ⟨d, hd, hgt, ho⟩ := sieve (k := 5) hp h27 hm (by decide)
      (by omega) hg rfl (by
        intro hdvd
        have := Nat.le_of_dvd (by decide : 0 < 2^5-1) hdvd
        omega) (Or.inr (by omega))
    have hd5 := (Nat.prime_five.eq_one_or_self_of_dvd d hd).resolve_left hgt.ne'
    exact h1 n hp hg (hd5 ▸ ho) passed hm
  · exact h2 n hp hg passed hm

end OMA.R_oeis_a217498_R2
