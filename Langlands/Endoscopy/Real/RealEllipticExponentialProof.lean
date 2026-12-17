import Langlands.Endoscopy.Real.RealEllipticExponentialStatement

/-! # Exponentials for the real form on paired axes -/

open scoped Matrix Matrix.Norms.Operator

namespace Langlands.Endoscopy.Real

open EvenOrthogonal (Index)
open EllipticFiltration EllipticKilling EllipticToral EllipticCone NormedSpace

variable {m : ℕ}

private theorem reindex_exp (e : Equiv.Perm (Index m)) (A : Mat m) :
    (exp A).submatrix e e = exp (A.submatrix e e) := by
  have hc : Continuous (Matrix.reindexRingEquiv ℂ e.symm) :=
    continuous_matrix fun i j => continuous_apply_apply (e i) (e j)
  exact NormedSpace.map_exp (Matrix.reindexRingEquiv ℂ e.symm) hc A

private theorem real_exp (X : algebra m) (hx : Rational X) :
    ∀ i j, star (exp (matrix X) (realIndex m i) (realIndex m j)) = exp (matrix X) i j := by
  let r := realIndex m
  have h : ((matrix X).submatrix r r)ᵀᴴ = matrix X := Matrix.ext fun i j => hx i j
  have he : ((exp (matrix X)).submatrix r r)ᵀᴴ = exp (matrix X) := by
    rw [reindex_exp, ← Matrix.exp_transpose, ← Matrix.exp_conjTranspose, h]
  exact fun i j => congrArg (fun A : Mat m => A i j) he

private theorem paired_mul_exp (X : algebra m) :
    (exp (matrix X))ᵀ.submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) *
      exp (matrix X) = 1 := by
  let s : Equiv.Perm (Index m) := Equiv.sumComm _ _
  have h : (matrix X)ᵀ.submatrix s s = -matrix X :=
    Matrix.ext fun i j => (neg_eq_iff_eq_neg.mpr (skew_entry X i j)).symm
  rw [← Matrix.exp_transpose, reindex_exp, h,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (matrix X)).neg_left, neg_add_cancel, exp_zero]

private theorem isometry_exp (X : algebra m) : EllipticFiltration.Isometry (exp (matrix X)) := by
  intro i j
  have he := congrArg (fun A : Mat m => A i.swap j) (paired_mul_exp X)
  simp only [Matrix.mul_apply, Matrix.one_apply] at he
  refine Eq.trans ?_ he
  refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun k => ?_
  change _ = exp (matrix X) k.swap.swap i.swap.swap * exp (matrix X) k.swap j
  rw [Sum.swap_swap, Sum.swap_swap]

private theorem det_exp (X : algebra m) : (exp (matrix X)).det = 1 := by
  let Y := (2 : ℂ)⁻¹ • X
  have hy : matrix Y = (2 : ℂ)⁻¹ • matrix X := map_smul LinearMap.toMatrix' _ X.val
  have hadd : matrix Y + matrix Y = matrix X := by
    rw [hy, ← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  have hd := congrArg Matrix.det (paired_mul_exp Y)
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, Matrix.det_one] at hd
  rw [← hadd, Matrix.exp_add_of_commute _ _ (Commute.refl _), Matrix.det_mul]
  exact hd

/-- The exponential of a real skew element preserves the pairing and the real structure,
and has determinant one. -/
theorem realEllipticExponential : RealEllipticExponentialStatement := by
  intro m X hx
  exact ⟨isometry_exp X, det_exp X, real_exp X hx⟩

end Langlands.Endoscopy.Real
