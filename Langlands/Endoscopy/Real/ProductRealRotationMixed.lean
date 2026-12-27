import Langlands.Endoscopy.Real.ProductRealRotationBlockValues
import Langlands.Endoscopy.Real.RealEllipticCrossStatement

/-! # Mixed roots and the scalar in the marked character formula -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

namespace SignBlock

open EllipticDiscriminant (deltaII deltaIV)

variable {ι : Type*} (u : ι → ℤˣ) (t : ι → ℂˣ)

/-- One choice of half the mixed roots, the negative block preceding the positive block. -/
def mixedRoot (a : Pos u × Neg u × Bool) : ℂ :=
  if a.2.2 then ((t a.2.1 * t a.1)⁻¹ : ℂˣ).val else (t a.1 / t a.2.1).val

variable [Fintype ι]

/-- Monomial restoring the trace difference from the two root factors. -/
def mixedShift : ℂˣ := ∏ _i : Pos u, ∏ j : Neg u, t j

def mixedDenominator : ℂ := EllipticDiscriminant.denominator (mixedRoot u t)

theorem mixedDenominator_mul_shift :
    mixedDenominator u t * (mixedShift u t : ℂ) = cross u t := by
  unfold mixedDenominator EllipticDiscriminant.denominator mixedShift cross
  simp only [Fintype.prod_prod_type,Units.coe_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool]
  simpa [mixedRoot,traceCoord,mul_assoc,mul_comm,mul_left_comm] using
    EllipticCross.pair_identity (t j) (t i)

/-- The product of the phase and inverse absolute discriminant factors, including
one minus sign per pair and the inverse shift monomial. -/
def mixedFactor (D : ℂ) : ℂ :=
  (-1) ^ (Fintype.card (Pos u) * Fintype.card (Neg u)) *
    (deltaII (mixedRoot u t) / deltaIV D) / (mixedShift u t : ℂ)

theorem mixedFactor_eq_inv_cross (ht : cross u t ≠ 0) :
    mixedFactor u t (mixedDenominator u t * star (mixedDenominator u t)) = (cross u t)⁻¹ := by
  rw [← mixedDenominator_mul_shift] at ht ⊢
  have hd := (mul_ne_zero_iff.mp ht).1
  have hi : Complex.I ^ Fintype.card (Pos u × Neg u × Bool) =
      (-1 : ℂ) ^ (Fintype.card (Pos u) * Fintype.card (Neg u)) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,← mul_assoc,Nat.mul_comm _ 2,
      pow_mul,Complex.I_sq]
  have hr := EllipticDiscriminant.ratio (mixedRoot u t) hd
  rw [hi] at hr
  unfold mixedFactor mixedDenominator
  replace hr := congrArg Inv.inv hr
  rw [inv_div,mul_inv] at hr
  rw [hr,mul_inv,← mul_assoc,mul_inv_cancel₀ (by simp),one_mul,
    div_eq_mul_inv]

end SignBlock

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock

variable {s : Shape} {m : ℕ} {z : PairSigns m}

/-- Expansion of the assignment coefficient before identifying its discriminant
as a determinant on the mixed directions. -/
theorem blockScalar_mixed (hn : s.NO = 2 * (m + 1)) (u v : PairSigns m)
    (b : RotationSigns z) {t : Coordinates s} (ht : denominator t ≠ 0) :
    blockScalar hn u v b t = ((signLabel m b.val v / signLabel m z u : ℂˣ) : ℂ) *
      shuffle (chamberSigns hn u) * mixedFactor (chamberSigns hn v) t
        (mixedDenominator (chamberSigns hn v) t * star (mixedDenominator (chamberSigns hn v) t)) := by
  have he : s.NO % 2 = 0 := by omega
  have h : cross (chamberSigns hn v) t ≠ 0 :=
    (block_denominators_ne he 1 (chamberSigns hn v) ht).2.2
  rw [mixedFactor_eq_inv_cross _ _ h,blockScalar,div_eq_mul_inv]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
