import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Binomial powers of a unipotent element -/

noncomputable section

open scoped BigOperators Polynomial PowerSeries

set_option autoImplicit false

namespace Langlands.Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem aeval_trunc_coe_of_pow_eq_zero
    {N : A} {d : ℕ} (hN : N ^ d = 0) (p : R[X]) :
    Polynomial.aeval N (PowerSeries.trunc d (p : R⟦X⟧)) = Polynomial.aeval N p := by
  have hdiv : Polynomial.X ^ d ∣ p - PowerSeries.trunc d (p : R⟦X⟧) := by
    refine Polynomial.X_pow_dvd_iff.mpr fun k hk => ?_
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, Polynomial.coeff_coe, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  symm
  rw [← sub_eq_zero, ← map_sub, hq, map_mul, Polynomial.aeval_X_pow, hN, zero_mul]

private theorem aeval_trunc_mul_of_pow_eq_zero
    {N : A} {d : ℕ} (hN : N ^ d = 0) (f g : R⟦X⟧) :
    Polynomial.aeval N (PowerSeries.trunc d (f * g)) =
      Polynomial.aeval N (PowerSeries.trunc d f) * Polynomial.aeval N (PowerSeries.trunc d g) := by
  rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
    aeval_trunc_coe_of_pow_eq_zero hN, map_mul]

variable [BinomialRing R]

/-- The binomial series of `(1 + N)^s` cut off before the `d`-th power of `N`. -/
def nilpotentBinomialPower (N : A) (d : ℕ) (s : R) : A :=
  Polynomial.aeval N (PowerSeries.trunc d (PowerSeries.binomialSeries R s))

theorem nilpotentBinomialPower_eq_sum (N : A) (d : ℕ) (s : R) :
    nilpotentBinomialPower N d s = ∑ n ∈ Finset.range d, Ring.choose s n • N ^ n := by
  simp [nilpotentBinomialPower, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
    Algebra.smul_def]

theorem nilpotentBinomialPower_add {N : A} {d : ℕ} (hN : N ^ d = 0) (s t : R) :
    nilpotentBinomialPower N d (s + t) = nilpotentBinomialPower N d s * nilpotentBinomialPower N d t := by
  simp only [nilpotentBinomialPower, PowerSeries.binomialSeries_add]
  exact aeval_trunc_mul_of_pow_eq_zero hN _ _

theorem nilpotentBinomialPower_natCast {N : A} {d : ℕ} (hN : N ^ d = 0) (k : ℕ) :
    nilpotentBinomialPower N d (k : R) = (1 + N) ^ k := by
  have hseries : (1 + PowerSeries.X : R⟦X⟧) ^ k = ↑((1 + Polynomial.X : R[X]) ^ k) := by simp
  rw [nilpotentBinomialPower, PowerSeries.binomialSeries_nat, hseries,
    aeval_trunc_coe_of_pow_eq_zero hN]
  simp

@[simp] theorem nilpotentBinomialPower_zero {N : A} {d : ℕ} (hN : N ^ d = 0) :
    nilpotentBinomialPower N d (0 : R) = 1 := by
  simpa only [Nat.cast_zero, pow_zero] using nilpotentBinomialPower_natCast (R := R) hN 0

@[simp] theorem nilpotentBinomialPower_one {N : A} {d : ℕ} (hN : N ^ d = 0) :
    nilpotentBinomialPower N d (1 : R) = 1 + N := by
  simpa only [Nat.cast_one, pow_one] using nilpotentBinomialPower_natCast (R := R) hN 1

theorem nilpotentBinomialPower_mul_neg {N : A} {d : ℕ} (hN : N ^ d = 0) (s : R) :
    nilpotentBinomialPower N d s * nilpotentBinomialPower N d (-s) = 1 := by
  rw [← nilpotentBinomialPower_add hN, add_neg_cancel, nilpotentBinomialPower_zero hN]

theorem commute_nilpotentBinomialPower_left {N T : A} (h : Commute N T) (d : ℕ) (s : R) :
    Commute (nilpotentBinomialPower N d s) T := by
  rw [nilpotentBinomialPower_eq_sum]
  exact Commute.sum_left _ _ _ fun n _ => (h.pow_left n).smul_left _

theorem commute_nilpotentBinomialPower {N M : A} (h : Commute N M) (d e : ℕ) (s t : R) :
    Commute (nilpotentBinomialPower N d s) (nilpotentBinomialPower M e t) :=
  commute_nilpotentBinomialPower_left
    (commute_nilpotentBinomialPower_left h.symm e t).symm d s

end Langlands.Algebra
