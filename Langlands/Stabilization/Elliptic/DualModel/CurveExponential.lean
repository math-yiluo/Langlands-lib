import Langlands.Stabilization.Elliptic.DualModel.Curves
import Langlands.Group.Mostow.JordanClosure

/-! # A polynomial one-parameter subgroup is the exponential of its velocity -/

noncomputable section

open Polynomial Matrix NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction.PolyCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℂ → GL ι ℂ} (hu : PolyCurve u)
include hu

/-- The polynomial matrix of the curve satisfies `M' = V M`, where `V` is the velocity. -/
theorem derivative_mat (i k : ι) :
    derivative (hu.mat i k) = ∑ e, C (hu.velocity i e) * hu.mat e k := by
  apply Polynomial.funext
  intro r
  have ht : taylor r (hu.mat i k) = ∑ e, hu.mat i e * C ((u r).val e k) := by
    apply Polynomial.funext
    intro s
    rw [taylor_eval, hu.mat_eval_apply, hu.add, Units.val_mul, Matrix.mul_apply, eval_finsetSum]
    simp [hu.mat_eval_apply]
  rw [← taylor_coeff_one, ht, finsetSum_coeff, eval_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [coeff_mul_C, eval_mul, eval_C, hu.mat_eval_apply]
  rfl

/-- The matrix of the coefficients of degree `k`. -/
def coeffMat (k : ℕ) : Matrix ι ι ℂ := (hu.mat).map (fun p => p.coeff k)

theorem coeffMat_zero : hu.coeffMat 0 = 1 := by
  ext i k
  rw [coeffMat, Matrix.map_apply, coeff_zero_eq_eval_zero, hu.mat_eval_apply, hu.zero]
  rfl

theorem coeffMat_succ (k : ℕ) :
    ((k : ℂ) + 1) • hu.coeffMat (k + 1) = hu.velocity * hu.coeffMat k := by
  ext i l
  have h := congrArg (fun p => p.coeff k) (hu.derivative_mat i l)
  simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, coeffMat, Matrix.map_apply]
  rw [← h, mul_comm]

/-- The coefficients of the curve are `V ^ k / k!`. -/
theorem coeffMat_eq (k : ℕ) :
    hu.coeffMat k = ((k.factorial : ℂ)⁻¹) • hu.velocity ^ k := by
  induction k with
  | zero => simp [hu.coeffMat_zero]
  | succ k ih =>
    have h := hu.coeffMat_succ k
    rw [ih, Matrix.mul_smul, ← pow_succ'] at h
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    calc hu.coeffMat (k + 1) = ((k : ℂ) + 1)⁻¹ • (((k : ℂ) + 1) • hu.coeffMat (k + 1)) := by
          rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
      _ = (((k + 1).factorial : ℂ)⁻¹) • hu.velocity ^ (k + 1) := by
          rw [h, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]

/-- A strict upper bound for the degrees of the entries. -/
def degBound : ℕ := (Finset.univ.sup fun ik : ι × ι => (hu.mat ik.1 ik.2).natDegree) + 1

theorem natDegree_lt (i k : ι) : (hu.mat i k).natDegree < hu.degBound :=
  Nat.lt_succ_of_le
    (Finset.le_sup (f := fun ik : ι × ι => (hu.mat ik.1 ik.2).natDegree) (Finset.mem_univ (i, k)))

/-- The velocity of a polynomial one-parameter subgroup is nilpotent. -/
theorem velocity_pow_degBound : hu.velocity ^ hu.degBound = 0 := by
  have h0 : hu.coeffMat hu.degBound = 0 := by
    ext i k
    exact coeff_eq_zero_of_natDegree_lt (hu.natDegree_lt i k)
  rw [hu.coeffMat_eq] at h0
  exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero (by exact_mod_cast
    (Nat.factorial_ne_zero _)))

theorem isNilpotent_velocity : IsNilpotent hu.velocity :=
  ⟨_, hu.velocity_pow_degBound⟩

/-- A polynomial one-parameter subgroup of `GL_n(ℂ)` is `r ↦ exp (r V)`, `V` its velocity. -/
theorem val_eq_exp (r : ℂ) : (u r).val = exp (r • hu.velocity) := by
  rw [Langlands.Group.Mostow.exp_smul_eq_sum_of_pow_eq_zero _ hu.velocity_pow_degBound]
  ext i k
  rw [← hu.mat_eval_apply, eval_eq_sum_range' (hu.natDegree_lt i k), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := congrFun (congrFun (hu.coeffMat_eq m) i) k
  rw [coeffMat, Matrix.map_apply] at h
  rw [h, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end Langlands.Stabilization.Elliptic.DualModelConstruction.PolyCurve
