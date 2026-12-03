import Langlands.GroupScheme.IntegralModel.StandardCongruenceMatrixEntryStatement
import Langlands.GroupScheme.IntegralModel.GeneralLinearCongruencePoints

/-! # Matrix entries of the standard general linear congruence groups -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.GeneralLinear

/-- The positive congruence level agrees with the entrywise congruence condition
on the actual generic matrix. -/
theorem standardCongruenceMatrixEntry : StandardCongruenceMatrixEntryStatement.{u} := by
  intro R K _ _ _ _ _ _ n r g A
  have mapIdentity (i j : Fin n) :
      algebraMap R K ((1 : Matrix (Fin n) (Fin n) R) i j) =
        (1 : Matrix (Fin n) (Fin n) K) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    intro i j
    let B : Matrix (Fin n) (Fin n) R := rationalPointsEquiv n (CommRingCat.of R) y
    refine ⟨B i j - (1 : Matrix (Fin n) (Fin n) R) i j,
      (mem_standardIntegralModel_congruenceKernelAt_iff R K r y).mp hy i j, ?_⟩
    dsimp only [A, B]
    rw [standardIntegralModel_integralPointMap, Matrix.GeneralLinearGroup.map_apply,
      map_sub, mapIdentity]
  · intro hg
    choose x hx hxMap using hg
    let B : Matrix (Fin n) (Fin n) R :=
      fun i j => x i j + (1 : Matrix (Fin n) (Fin n) R) i j
    have hDepth : IsLocalRing.maximalIdeal R ^ (r : ℕ) ≤ IsLocalRing.maximalIdeal R := by
      simpa only [pow_one] using
        (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal R) (show 1 ≤ (r : ℕ) from r.pos))
    have hReduction : (IsLocalRing.residue R).mapMatrix B = 1 := by
      ext i j
      have hZero := (IsLocalRing.residue_eq_zero_iff (x i j)).mpr (hDepth (hx i j))
      change (IsLocalRing.residue R) (x i j + (1 : Matrix (Fin n) (Fin n) R) i j) = _
      rw [map_add, hZero, zero_add]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hDet : IsUnit B.det := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      rw [RingHom.map_det, hReduction, Matrix.det_one]
      exact one_ne_zero
    let U : GL (Fin n) R := ((Matrix.isUnit_iff_isUnit_det B).mpr hDet).unit
    have hU : (U : Matrix (Fin n) (Fin n) R) = B := IsUnit.unit_spec _
    have hUEntry : ∀ i j, U i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈
        (IsLocalRing.maximalIdeal R) ^ (r : ℕ) := by
      intro i j
      rw [hU]
      simpa only [B, add_sub_cancel_right] using hx i j
    let y := standardCongruencePoint R K r U hUEntry
    suffices hy : (y : rationalPoints (groupScheme (Fin n) (CommRingCat.of K))) = g by
      exact hy ▸ y.property
    apply (rationalPointsEquiv n (CommRingCat.of K)).injective
    rw [standardCongruencePoint_matrix]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.map_apply, hU]
    simp only [B, map_add, hxMap, mapIdentity, sub_add_cancel, A]

end Langlands.GroupScheme.GeneralLinear
