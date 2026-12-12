import Langlands.Representation.RealReductive.LefschetzWeylDeterminantStatement
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-! # Factorization and positivity of the determinant contribution -/

noncomputable section

namespace Langlands.RealReductive

open LinearMap Module Polynomial Set

set_option autoImplicit false

universe u v

private theorem det_one_sub_pos {V : Type v} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (L : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x, B x x = 0 → x = 0) (hL : ∀ x y, B (L x) (L y) = B x y)
    (hFix : ∀ x, L x = x → x = 0) :
    0 < (LinearMap.id - L.toLinearMap).det := by
  let F (t : ℝ) : V →ₗ[ℝ] V := LinearMap.id - t • L.toLinearMap
  let b := Module.finBasis ℝ V
  have hCont : Continuous (fun t => (F t).det) := by
    simp only [← LinearMap.det_toMatrix b, F, map_sub, map_smul]
    exact ((continuous_const : Continuous (fun _ : ℝ => LinearMap.toMatrix b b
      (LinearMap.id : V →ₗ[ℝ] V))).sub
        (continuous_id.smul (continuous_const (y := LinearMap.toMatrix b b L.toLinearMap)))).matrix_det
  have hNe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (F t).det ≠ 0 := by
    rw [ne_eq, det_eq_zero_iff_ker_ne_bot, not_ne_iff, ker_eq_bot']
    intro x hx
    have hEq : x = t • L x := sub_eq_zero.mp hx
    by_contra hX
    have hQ : B x x ≠ 0 := fun h => hX (hB x h)
    have hScal := congrArg (fun y => B y y) hEq
    have htSq : t * t = 1 := mul_right_cancel₀ hQ (by
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hL, one_mul]
        using hScal.symm)
    have htOne : t = 1 := by nlinarith [ht.1, ht.2]
    apply hX
    apply hFix x
    simpa only [htOne, one_smul] using hEq.symm
  have hStart : (F 0).det = 1 := by simp [F]
  have hEnd : F 1 = LinearMap.id - L.toLinearMap := by simp [F]
  by_contra hNonpos
  have hZero : (0 : ℝ) ∈ Icc ((F 1).det) ((F 0).det) := by
    rw [hEnd, hStart]
    exact ⟨le_of_not_gt hNonpos, zero_le_one⟩
  obtain ⟨t, ht, hdet⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hCont.continuousOn hZero
  exact hNe t ht hdet

private theorem abs_charpoly_coeff_prodMap_at_ker {U : Type u} {V : Type v}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : U →ₗ[ℝ] U) (D : V →ₗ[ℝ] V) :
    let d := finrank ℝ (ker A)
    |(A.prodMap D).charpoly.coeff d| = |A.charpoly.coeff d| * |D.det| := by
  let d := finrank ℝ (ker A)
  have hBound : d ≤ A.charpoly.rootMultiplicity 0 := by
    change finrank ℝ (ker A) ≤ A.charpoly.rootMultiplicity 0
    rw [← Module.End.eigenspace_zero A]
    exact A.finrank_eigenspace_le 0
  obtain ⟨q, hq⟩ : X ^ d ∣ A.charpoly := by
    simpa only [map_zero, sub_zero] using (le_rootMultiplicity_iff A.charpoly_monic.ne_zero).mp hBound
  have hCoeff (p : ℝ[X]) : (X ^ d * p).coeff d = p.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul p d 0
  change |(A.prodMap D).charpoly.coeff d| = |A.charpoly.coeff d| * |D.det|
  rw [charpoly_prodMap, hq, mul_assoc, hCoeff, hCoeff, mul_coeff_zero, abs_mul,
    D.det_eq_sign_charpoly_coeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The absolute Weyl coefficient acquires the positive determinant of the block with
zero fixed space, which is unchanged on passing to the inverse automorphism. -/
theorem lefschetzWeylDeterminant : LefschetzWeylDeterminantStatement.{u, v} := by
  intro U V _ _ _ _ _ _ A L B hB hL hFix
  let D : V →ₗ[ℝ] V := LinearMap.id - L.toLinearMap
  let E : V →ₗ[ℝ] V := LinearMap.id - L.symm.toLinearMap
  have hLinv (x y : V) : B (L.symm x) (L.symm y) = B x y := by
    simpa only [L.apply_symm_apply] using (hL (L.symm x) (L.symm y)).symm
  have hFixInv (x : V) (hx : L.symm x = x) : x = 0 :=
    hFix x (L.symm_apply_eq.mp hx).symm
  have hD : 0 < D.det := det_one_sub_pos L B hB hL hFix
  have hE : 0 < E.det := det_one_sub_pos L.symm B hB hLinv hFixInv
  have hComp : E = (-L.symm.toLinearMap).comp D := by
    ext x
    change x - L.symm x = -L.symm (x - L x)
    rw [map_sub, L.symm_apply_apply, neg_sub]
  have hBnd : B.Nondegenerate := ⟨fun x hx => hB x (hx x), fun y hy => hB y (hy y)⟩
  have hDet := TwistedWeyl.abs_det_eq_one_of_form L.symm B hBnd hLinv
  have hEq : |E.det| = |D.det| := by
    rw [hComp, det_comp, abs_mul, ← neg_one_smul ℝ L.symm.toLinearMap, det_smul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hDet, one_mul]
  have hFactor := abs_charpoly_coeff_prodMap_at_ker A D
  rw [abs_of_pos hD] at hFactor
  rw [abs_of_pos hD, abs_of_pos hE] at hEq
  exact ⟨hD, hEq.symm, hFactor⟩

end Langlands.RealReductive
