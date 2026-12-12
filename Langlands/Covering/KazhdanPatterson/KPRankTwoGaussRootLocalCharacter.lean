import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussLineContinuation

/-! # Local components of the Gauss root character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.GaloisCohomology (mem_unitsPow)
open Langlands.Global
open scoped NumberField NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]
  {S : Finset (FinitePlace K)} {n : ℕ}

/-- The product of local root-character values with the inverses of the Borel factors
appearing in Theorem II.3.3, evaluated at roots of the power coordinates. -/
def kpGaussRootLocalValue (n : ℕ) (η : HeckeCharacter K)
    (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
    (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ) : ℂ :=
  (∏ v : ↥S, ((η.finiteComponent v.val (a v))⁻¹ : ℂˣ) *
    ((‖(a v).val‖ ^ (-(n : ℤ)) : ℝ) : ℂ)) *
    ∏ w : InfinitePlace K, ((η.infiniteComponent w (b w))⁻¹ : ℂˣ) *
      ((‖(b w).val‖ ^ (-((n * w.mult : ℕ) : ℤ)) : ℝ) : ℂ)

private theorem exp_neg_nat_log_pow (r : ℝ) (hr : 0 < r) (n m : ℕ) :
    Complex.exp (-(n : ℂ) * (Real.log (r ^ m) : ℂ)) =
      ((r ^ (-((n * m : ℕ) : ℤ)) : ℝ) : ℂ) := by
  rw [Real.log_pow, ← Real.rpow_intCast, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- The local factors of the Gauss root character recover the original character on
the powers at `S` and at infinity. -/
theorem KPGaussSeriesCharacter.IsHeckeExtension.rootLocalValue
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
    (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ) :
    (φ.localCharacter (fun v => ⟨a v ^ n, mem_unitsPow.mpr ⟨a v, rfl⟩⟩,
        fun w => ⟨b w ^ n, mem_unitsPow.mpr ⟨b w, rfl⟩⟩) : ℂ) =
      kpGaussRootLocalValue n (kpGaussRootCharacter n χ) a b := by
  have hlocal :
      ((φ.localCharacter (fun v => ⟨a v ^ n, mem_unitsPow.mpr ⟨a v, rfl⟩⟩,
          fun w => ⟨b w ^ n, mem_unitsPow.mpr ⟨b w, rfl⟩⟩) : ℂˣ) : ℂ) =
        ↑((∏ v : ↥S, χ.finiteComponent v.val (a v)) *
          (∏ w : InfinitePlace K, χ.infiniteComponent w (b w))) :=
    congrArg (fun z : ℂˣ => (z : ℂ)) (hχ.2 a b).symm
  rw [hlocal, kpGaussRootLocalValue, Units.val_mul, Units.coe_prod, Units.coe_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    have hpos : 0 < ‖(a v).val‖ := norm_pos_iff.mpr (a v).ne_zero
    have hnorm := exp_neg_nat_log_pow _ hpos n 1
    rw [pow_one, mul_one] at hnorm
    have hne : (((‖(a v).val‖ ^ (-(n : ℤ)) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast zpow_ne_zero (-(n : ℤ)) hpos.ne'
    change (χ.finiteComponent v.val (a v) : ℂ) = (↑(((χ.finiteComponent v.val (a v))⁻¹ *
      (HeckeCharacter.normPower K (-(n : ℂ))).finiteComponent v.val (a v))⁻¹) : ℂ) * _
    rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      HeckeCharacter.normPower_finiteComponent, hnorm,
      mul_right_comm, inv_mul_cancel₀ hne, one_mul]
  · refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < ‖(b w).val‖ := norm_pos_iff.mpr (b w).ne_zero
    have hnorm :
        ((HeckeCharacter.normPower K (-(n : ℂ))).infiniteComponent w (b w) : ℂ) =
          ((‖(b w).val‖ ^ (-((n * w.mult : ℕ) : ℤ)) : ℝ) : ℂ) := by
      change (HeckeCharacter.normPower K (-(n : ℂ)) (infiniteClassInclusion K w (b w)) : ℂ) = _
      rw [HeckeCharacter.normPower_apply, IdeleAbsoluteValue.coe_ideleClass_infiniteClassInclusion]
      exact exp_neg_nat_log_pow _ hpos n w.mult
    have hne : (((‖(b w).val‖ ^ (-((n * w.mult : ℕ) : ℤ)) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast zpow_ne_zero (-((n * w.mult : ℕ) : ℤ)) hpos.ne'
    change (χ.infiniteComponent w (b w) : ℂ) = (↑(((χ.infiniteComponent w (b w))⁻¹ *
      (HeckeCharacter.normPower K (-(n : ℂ))).infiniteComponent w (b w))⁻¹) : ℂ) * _
    rw [mul_inv_rev, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, hnorm, mul_right_comm, inv_mul_cancel₀ hne, one_mul]

/-- The Gauss root character is unramified at each finite place outside `S`. -/
theorem KPGaussSeriesCharacter.IsHeckeExtension.rootUnramifiedAt
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    (v : FinitePlace K) (hv : v ∉ S) : (kpGaussRootCharacter n χ).IsUnramifiedAt v := by
  intro a ha
  change (χ.finiteComponent v a)⁻¹ *
    (HeckeCharacter.normPower K (-(n : ℂ))).finiteComponent v a = 1
  rw [hχ.1 v hv a ha,
    HeckeCharacter.normPower_isUnramifiedAt K _ v a ha, inv_one, mul_one]

end Langlands.KazhdanPatterson
