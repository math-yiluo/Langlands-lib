import Langlands.Endoscopy.Weighted.FineEllipticLifts

/-! # Centre indices in a comparison of refined traces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.EndoscopicLifts
variable {T : Type*} [CommGroup T] (D : EndoscopicLifts T)

/-- Subgroups used in the two point-count normalizations. Both lower subgroups
have finite index in a common group containing the larger Levi centre. -/
structure TraceCenters where
  W : Subgroup T
  U : Subgroup T
  V : Subgroup T
  original : U ≤ D.M
  stable : V ≤ D.M'
  fixed : D.M' ≤ W
  originalFinite : U.relIndex W ≠ 0
  stableFinite : V.relIndex W ≠ 0

namespace TraceCenters
variable {D} (Z : D.TraceCenters)

/-- Compare the two component counts through the common upper subgroup. -/
theorem index_eq (hM : D.M ≤ D.M') :
    Z.U.relIndex Z.W * Z.V.relIndex D.M' =
      Z.U.relIndex D.M * D.leviIndex * Z.V.relIndex Z.W := by
  rw [leviIndex, centerIndex, Subgroup.relIndex_mul_relIndex _ _ _ Z.original hM,
    ← Subgroup.relIndex_mul_relIndex _ _ _ (Z.original.trans hM) Z.fixed,
    ← Subgroup.relIndex_mul_relIndex _ _ _ Z.stable Z.fixed]
  ac_rfl

theorem original_ne_zero (hM : D.M ≤ D.M') : Z.U.relIndex D.M ≠ 0 := by
  have h := Z.originalFinite
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ Z.original (hM.trans Z.fixed)] at h
  exact left_ne_zero_of_mul h

/-- Cancellation in the ratio of component counts and torus indices. -/
theorem ratio (hM : D.M ≤ D.M') :
    (Z.U.relIndex D.M : ℂ)⁻¹ * (Z.V.relIndex D.M' : ℂ) / Z.V.relIndex Z.W =
      (D.leviIndex : ℂ) / Z.U.relIndex Z.W := by
  have hm : (Z.U.relIndex D.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Z.original_ne_zero hM)
  have ht : (Z.U.relIndex Z.W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Z.originalFinite
  have ht' : (Z.V.relIndex Z.W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Z.stableFinite
  have hc := congrArg (Nat.cast : ℕ → ℂ) (Z.index_eq hM)
  simp only [Nat.cast_mul] at hc
  field_simp
  linear_combination hc

end TraceCenters

namespace Refinement
variable {D} (R : D.Refinement) [Fintype D.inducedElliptic]

/-- The averaged original trace and each stable trace imply the ordinary
elliptic expansion when their common scalar and power factors agree. -/
theorem comparison (h : D.Full) (hM : D.M ≤ D.M') (Z : D.TraceCenters)
    (c α : ℂ) (β γ : D.inducedElliptic → ℂ) (hc : c ≠ 0) (hα : α ≠ 0)
    (hprod : ∀ q, β q * γ q = α)
    (J : ℂ) (S : D.inducedElliptic → ℂ) (τ : R.Fine → ℂ)
    (hJ : c * α / Z.U.relIndex Z.W * J = (Z.U.relIndex D.M : ℂ)⁻¹ *
      ∑ s : R.Fine, β s.1 * τ s)
    (hS : ∀ s : R.Fine, τ s = c * γ s.1 * Z.V.relIndex D.M' /
      ((Z.V.relIndex Z.W : ℂ) * R.ambientIndex s.1) * S s.1) :
    J = D.expand S := by
  have ht : (Z.U.relIndex Z.W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Z.originalFinite
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero hc hα) ht)
  rw [hJ, R.expand_eq_sum h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hS, ← hprod s.1]
  calc
    _ = c * (β s.1 * γ s.1) *
        ((Z.U.relIndex D.M : ℂ)⁻¹ * (Z.V.relIndex D.M' : ℂ) / Z.V.relIndex Z.W) *
        ((R.ambientIndex s.1 : ℂ)⁻¹ * S s.1) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by rw [Z.ratio hM]; ring

end Refinement
end Langlands.Endoscopy.Weighted.EndoscopicLifts
