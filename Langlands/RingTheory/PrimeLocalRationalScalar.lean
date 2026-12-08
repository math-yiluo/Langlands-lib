import Langlands.RingTheory.PrimeLocalIntegers
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Prime-local scalars from rational numbers integral at a prime -/

noncomputable section

namespace Langlands.PrimeLocalIntegers

variable (p : ℕ) [Fact p.Prime]

private theorem denominator_mem_primeCompl (q : ℚ)
    (hq : 0 ≤ (q : ℚ_[p]).valuation) :
    (q.den : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
  have hval : 0 ≤ padicValRat p q := by rwa [Padic.valuation_ratCast] at hq
  rw [padicValRat_def] at hval
  have hden : padicValNat p q.den = 0 := by
    rcases q.num_or_den_zero_padicVal (Fact.out : p.Prime) with hnum | hden
    · rw [hnum] at hval
      omega
    · exact hden
  rw [mem_primeCompl_iff, Int.natCast_dvd_natCast, dvd_iff_padicValNat_ne_zero q.den_ne_zero]
  exact not_not_intro hden

/-- A rational number of nonnegative `p`-adic valuation, as a scalar in `ℤ_(p)`. -/
def ofRat (q : ℚ) (hq : 0 ≤ (q : ℚ_[p]).valuation) : PrimeLocalIntegers p :=
  IsLocalization.mk' _ q.num ⟨(q.den : ℤ), denominator_mem_primeCompl p q hq⟩

@[simp] theorem toRat_ofRat (q : ℚ) (hq : 0 ≤ (q : ℚ_[p]).valuation) :
    toRat p (ofRat p q hq) = q := by
  have h := congrArg (toRat p) <| IsLocalization.mk'_spec (PrimeLocalIntegers p) q.num
    (⟨(q.den : ℤ), denominator_mem_primeCompl p q hq⟩ : (Ideal.span {(p : ℤ)}).primeCompl)
  change toRat p (ofRat p q hq * algebraMap ℤ (PrimeLocalIntegers p) (q.den : ℤ)) =
    toRat p (algebraMap ℤ (PrimeLocalIntegers p) q.num) at h
  have hcast (z : ℤ) : toRat p (algebraMap ℤ (PrimeLocalIntegers p) z) = (z : ℚ) :=
    DFunLike.congr_fun (RingHom.ext_int ((toRat p).comp (algebraMap ℤ (PrimeLocalIntegers p)))
      (Int.castRingHom ℚ)) z
  rw [map_mul, hcast, hcast, Int.cast_natCast] at h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  exact ((eq_div_iff hden).mpr h).trans q.num_div_den

/-- A rational unit whose value and inverse are integral at `p` is a unit of `ℤ_(p)`. -/
def unitOfRat (q : ℚˣ) (hq : 0 ≤ ((q : ℚ) : ℚ_[p]).valuation)
    (hi : 0 ≤ (((q⁻¹ : ℚˣ) : ℚ) : ℚ_[p]).valuation) : (PrimeLocalIntegers p)ˣ where
  val := ofRat p q hq
  inv := ofRat p (q⁻¹ : ℚˣ) hi
  val_inv := (toRat_injective (p := p)) (by simp)
  inv_val := (toRat_injective (p := p)) (by simp)

@[simp] theorem toRat_unitOfRat (q : ℚˣ) (hq : 0 ≤ ((q : ℚ) : ℚ_[p]).valuation)
    (hi : 0 ≤ (((q⁻¹ : ℚˣ) : ℚ) : ℚ_[p]).valuation) :
    toRat p (unitOfRat p q hq hi) = q :=
  toRat_ofRat p q hq

end Langlands.PrimeLocalIntegers
