import Langlands.Endoscopy.Real.RealEllipticKillingStatement

/-! # The adjoint trace on paired orthogonal axes -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration
attribute [local instance 100] LieRing.ofAssociativeRing

namespace EllipticKilling

variable {m : ℕ}

/-- Transposition relative to the form pairing opposite axes. -/
private def reflect : Module.End ℂ (Mat m) where
  toFun A := Matrix.of fun i j => A j.swap i.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reflect_apply (A : Mat m) (i j : Index m) :
    reflect A i j = A j.swap i.swap := rfl

private theorem reflect_skew (X : algebra m) : reflect (matrix X) = -matrix X := by
  ext i j
  exact (neg_eq_iff_eq_neg.mpr (skew_entry X i j)).symm

private theorem trace_reflect (A : Mat m) : (reflect A).trace = A.trace := by
  exact Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun i => rfl

private theorem trace_skew (X : algebra m) : (matrix X).trace = 0 := by
  have h := trace_reflect (matrix X)
  rw [reflect_skew, Matrix.trace_neg] at h
  exact neg_eq_self.mp h

private theorem reflect_one : reflect (1 : Mat m) = 1 := by
  ext i j
  simp [reflect_apply, Matrix.one_apply, Sum.swap_leftInverse.injective.eq_iff, eq_comm]

private def inclusion (m : ℕ) : algebra m →ₗ[ℂ] Mat m :=
  LinearMap.toMatrix'.toLinearMap.comp (algebra m).incl.toLinearMap

/-- Projection to the skew part in the signed coordinates. -/
private def project (m : ℕ) : Mat m →ₗ[ℂ] algebra m :=
  let P : Module.End ℂ (Mat m) := (2 : ℂ)⁻¹ • (LinearMap.id - reflect)
  (Matrix.toLin'.toLinearMap.comp P).codRestrict (algebra m).toSubmodule (by
    intro A i j
    change LinearMap.toMatrix' (Matrix.toLin' (P A)) i j =
      -LinearMap.toMatrix' (Matrix.toLin' (P A)) j.swap i.swap
    simp only [LinearMap.toMatrix'_toLin', P, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Matrix.smul_apply, Matrix.sub_apply, reflect_apply,
      Sum.swap_swap, ← smul_neg, neg_sub])

private theorem matrix_project (A : Mat m) :
    matrix (project m A) = (2 : ℂ)⁻¹ • (A - reflect A) := LinearMap.toMatrix'_toLin' _

private theorem project_matrix (X : algebra m) : project m (matrix X) = X := by
  apply Subtype.ext
  apply LinearMap.toMatrix'.injective
  change matrix (project m (matrix X)) = matrix X
  rw [matrix_project, reflect_skew, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

private theorem trace_matrix_units (T : Module.End ℂ (Mat m)) :
    LinearMap.trace ℂ (Mat m) T = ∑ i, ∑ j, T (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Index m) (Index m)),
    Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  rfl

private theorem trace_via_projection (T : Module.End ℂ (algebra m)) :
    LinearMap.trace ℂ (algebra m) T =
      ∑ i, ∑ j, matrix (T (project m (Matrix.single i j 1))) i j := by
  have h : T = (T ∘ₗ project m) ∘ₗ inclusion m := by
    apply LinearMap.ext
    intro X
    change T X = T (project m (matrix X))
    rw [project_matrix]
  conv => lhs; rw [h, LinearMap.trace_comp_comm', trace_matrix_units]
  rfl

private theorem reflect_single (i j : Index m) :
    reflect (Matrix.single i j 1 : Mat m) = Matrix.single j.swap i.swap 1 := by
  have hs (p q : Index m) : p = q.swap ↔ p.swap = q := by
    rw [← Sum.swap_leftInverse.injective.eq_iff (a := p) (b := q.swap), Sum.swap_swap]
  ext r s
  simp only [reflect_apply, Matrix.single_apply, hs, and_comm]

private theorem mul_single_mul (U V : Mat m) (r s i j : Index m) :
    (U * (Matrix.single r s 1 : Mat m) * V) i j = U i r * V s j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · simp

private theorem trace_project_mul (U V : Mat m) :
    (∑ i, ∑ j, (U * matrix (project m (Matrix.single i j 1)) * V) i j) =
      (2 : ℂ)⁻¹ * (U.trace * V.trace - (U * reflect V).trace) := by
  simp only [matrix_project, reflect_single, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_single_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun j => ?_
  change U i j.swap * V i.swap j = U i j.swap * V i.swap j.swap.swap
  rw [Sum.swap_swap]

private theorem matrix_bracket (X Y : algebra m) :
    matrix ⁅X, Y⁆ = matrix X * matrix Y - matrix Y * matrix X := by
  change LinearMap.toMatrix' (X.val * Y.val - Y.val * X.val) = _
  rw [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  rfl

private theorem matrix_double_bracket (X Y Z : algebra m) :
    matrix ⁅X, ⁅Y, Z⁆⁆ =
      matrix X * matrix Y * matrix Z * 1 - matrix X * matrix Z * matrix Y -
      (matrix Y * matrix Z * matrix X - 1 * matrix Z * (matrix Y * matrix X)) := by
  simp only [matrix_bracket, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]

end EllipticKilling

open EllipticKilling

/-- The vector trace formula for all signed axis sets, including one pair. -/
theorem realEllipticKilling : RealEllipticKillingStatement := by
  intro m X Y
  rw [killingForm_apply_apply, trace_via_projection]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, matrix_double_bracket, Matrix.sub_apply,
    Finset.sum_sub_distrib, trace_project_mul]
  rw [reflect_one, mul_one, one_mul, trace_reflect, reflect_skew, reflect_skew,
    mul_neg, mul_neg, Matrix.trace_neg, Matrix.trace_neg, trace_skew, trace_skew,
    Matrix.trace_mul_comm (matrix Y) (matrix X), Matrix.trace_one]
  simp only [Index, Half, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  ring

end Langlands.Endoscopy.Real
