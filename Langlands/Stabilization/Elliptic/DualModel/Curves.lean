import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Complex.Basic

/-! # Polynomial one-parameter subgroups of `GL_n(ℂ)` -/

noncomputable section

open Polynomial

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The coefficient of degree one of a rescaled polynomial. -/
theorem coeff_one_comp_C_mul_X (p : ℂ[X]) (μ : ℂ) : (p.comp (C μ * X)).coeff 1 = μ * p.coeff 1 := by
  rw [← taylor_zero (p.comp (C μ * X)), taylor_coeff_one, derivative_comp, eval_mul,
    derivative_C_mul_X, eval_C, eval_comp, eval_mul, eval_C, eval_X, mul_zero,
    ← taylor_coeff_one, taylor_zero]

/-- An additive one-parameter subgroup of invertible matrices with polynomial entries. -/
structure PolyCurve (u : ℂ → GL m ℂ) : Prop where
  add : ∀ r s, u (r + s) = u r * u s
  poly : ∀ i k, ∃ p : ℂ[X], ∀ r, (u r).val i k = p.eval r

namespace PolyCurve

variable {u : ℂ → GL m ℂ} (hu : PolyCurve u)
include hu

theorem zero : u 0 = 1 := by
  have h := hu.add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

/-- The matrix of polynomial entries. -/
def mat : Matrix m m ℂ[X] := fun i k => (hu.poly i k).choose

theorem mat_eval (r : ℂ) : (hu.mat).map (Polynomial.eval r) = (u r).val := by
  ext i k
  exact ((hu.poly i k).choose_spec r).symm

theorem mat_eval_apply (r : ℂ) (i k : m) : (hu.mat i k).eval r = (u r).val i k := by
  have := congrFun (congrFun (hu.mat_eval r) i) k
  simpa using this

/-- The velocity at the origin. -/
def velocity : Matrix m m ℂ := (hu.mat).map (fun p => p.coeff 1)

/-- The inverse matrix, given by evaluation at `-r`. -/
def matInv : Matrix m m ℂ[X] := (hu.mat).map (fun p => p.comp (-X))

theorem matInv_eval_apply (r : ℂ) (i k : m) : (hu.matInv i k).eval r = (u (-r)).val i k := by
  simp [matInv, eval_comp, hu.mat_eval_apply]

theorem mat_mul_matInv : hu.mat * hu.matInv = 1 := by
  refine Matrix.ext fun i k => ?_
  apply Polynomial.funext
  intro r
  have h : (u r * u (-r)).val i k = (1 : Matrix m m ℂ) i k := by
    rw [← hu.add, add_neg_cancel, hu.zero]
    rfl
  rw [Matrix.mul_apply, eval_finsetSum]
  simp only [eval_mul, hu.mat_eval_apply, hu.matInv_eval_apply]
  rw [← Matrix.mul_apply, ← Units.val_mul, h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem matInv_mul_mat : hu.matInv * hu.mat = 1 := by
  refine Matrix.ext fun i k => ?_
  apply Polynomial.funext
  intro r
  have h : (u (-r) * u r).val i k = (1 : Matrix m m ℂ) i k := by
    rw [← hu.add, neg_add_cancel, hu.zero]
    rfl
  rw [Matrix.mul_apply, eval_finsetSum]
  simp only [eval_mul, hu.mat_eval_apply, hu.matInv_eval_apply]
  rw [← Matrix.mul_apply, ← Units.val_mul, h, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The curve as an invertible matrix over the polynomial ring. -/
def toGL : GL m ℂ[X] := ⟨hu.mat, hu.matInv, hu.mat_mul_matInv, hu.matInv_mul_mat⟩

theorem toGL_map (r : ℂ) :
    Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom r) hu.toGL = u r := by
  apply Units.ext
  exact hu.mat_eval r

/-- An injective polynomial one-parameter subgroup has nonzero velocity. -/
theorem velocity_ne_zero (hinj : Function.Injective u) : hu.velocity ≠ 0 := by
  intro h0
  have hder : ∀ i k, derivative (hu.mat i k) = 0 := by
    intro i k
    apply Polynomial.funext
    intro r
    rw [eval_zero, ← taylor_coeff_one]
    have ht : taylor r (hu.mat i k) = ∑ e, hu.mat i e * C ((u r).val e k) := by
      apply Polynomial.funext
      intro s
      rw [taylor_eval, hu.mat_eval_apply, hu.add, Units.val_mul, Matrix.mul_apply,
        eval_finsetSum]
      simp [hu.mat_eval_apply]
    rw [ht, finsetSum_coeff]
    have : ∀ e, (hu.mat i e * C ((u r).val e k)).coeff 1 = hu.velocity i e * (u r).val e k := by
      intro e
      rw [coeff_mul_C]
      rfl
    simp only [this, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have hconst : ∀ r, u r = u 0 := by
    intro r
    apply Units.ext
    ext i k
    rw [← hu.mat_eval_apply, ← hu.mat_eval_apply]
    have hn := derivative_eq_zero.mp (hder i k)
    rw [eq_C_of_natDegree_eq_zero hn, eval_C, eval_C]
  exact one_ne_zero (hinj ((hconst 1).trans (hconst 0).symm))

/-- Scaling of the parameter multiplies the velocity. -/
theorem velocity_scale (μ lam : ℂ) (i k : m)
    (h : ∀ r, lam * (u r).val i k = (u (μ * r)).val i k) :
    lam * hu.velocity i k = μ * hu.velocity i k := by
  have hp : C lam * hu.mat i k = (hu.mat i k).comp (C μ * X) := by
    apply Polynomial.funext
    intro r
    rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, hu.mat_eval_apply,
      hu.mat_eval_apply]
    exact h r
  have hc := congrArg (fun p => p.coeff 1) hp
  simp only [coeff_C_mul] at hc
  rw [coeff_one_comp_C_mul_X] at hc
  exact hc

end PolyCurve

end Langlands.Stabilization.Elliptic.DualModelConstruction
