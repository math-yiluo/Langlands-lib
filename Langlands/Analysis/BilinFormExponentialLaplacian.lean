import Langlands.Analysis.BilinFormLaplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open Function
open scoped ContDiff

namespace Langlands.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (b : Module.Basis ι ℝ V)

/-- The extended inverse quadratic form on a complex-valued covector. -/
def complexCovectorQuadratic (ℓ : V →L[ℝ] ℂ) : ℂ :=
  ∑ i, ℓ (B.dualBasis hB b i) * ℓ (b i)

private theorem fderiv_const_mul_exp_linear (c : ℂ) (ℓ : V →L[ℝ] ℂ) (x v : V) :
    fderiv ℝ (fun y => c * Complex.exp (ℓ y)) x v = ℓ v * (c * Complex.exp (ℓ x)) := by
  have h := (ℓ.hasFDerivAt (x := x)).cexp.const_mul c
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- A complex exponential of a linear form is an eigenfunction of the
    constant-coefficient quadratic operator. -/
theorem bilinFormLaplacian_const_mul_exp_linear (c : ℂ) (ℓ : V →L[ℝ] ℂ) (x : V) :
    bilinFormLaplacian B hB b (fun y => c * Complex.exp (ℓ y)) x =
      complexCovectorQuadratic B hB b ℓ * (c * Complex.exp (ℓ x)) := by
  let F (y : V) := c * Complex.exp (ℓ y)
  have hF : ContDiff ℝ 2 F := contDiff_const.mul ℓ.contDiff.cexp
  change bilinFormLaplacian B hB b F x = _
  simp only [bilinFormLaplacian, iteratedFDeriv_two_apply, Fin.snoc_apply_zero,
    show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last, complexCovectorQuadratic, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := B.dualBasis hB b i
  let A := ContinuousLinearMap.apply ℝ ℂ (b i)
  have hdiff := ((hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x).hasFDerivAt
  have hA := (A.hasFDerivAt.comp x hdiff).fderiv
  have hfun : A ∘ fderiv ℝ F = fun y => (ℓ (b i) * c) * Complex.exp (ℓ y) := by
    funext y
    change fderiv ℝ F y (b i) = _
    rw [fderiv_const_mul_exp_linear c ℓ y (b i), mul_assoc]
  rw [hfun] at hA
  change fderiv ℝ (fderiv ℝ F) x v (b i) = _
  rw [← show fderiv ℝ (fun y => (ℓ (b i) * c) * Complex.exp (ℓ y)) x v =
    fderiv ℝ (fderiv ℝ F) x v (b i) from congrArg (fun T : V →L[ℝ] ℂ => T v) hA]
  rw [fderiv_const_mul_exp_linear]
  ring

/-- The quadratic value of a covector is independent of the basis used to contract it. -/
theorem complexCovectorQuadratic_basis_independent {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Basis κ ℝ V) (ℓ : V →L[ℝ] ℂ) :
    complexCovectorQuadratic B hB b ℓ = complexCovectorQuadratic B hB c ℓ := by
  have h := bilinFormLaplacian_basis_independent B hB b c (fun x => (1 : ℂ) * Complex.exp (ℓ x)) 0
  simpa only [bilinFormLaplacian_const_mul_exp_linear, map_zero, Complex.exp_zero, mul_one] using h

/-- A finite sum of exponentials with the same quadratic eigenvalue
    satisfies the common eigen-equation. -/
theorem bilinFormLaplacian_sum_exp_linear {κ : Type*} (s : Finset κ)
    (c : κ → ℂ) (ℓ : κ → V →L[ℝ] ℂ) (eigenvalue : ℂ)
    (hℓ : ∀ j ∈ s, complexCovectorQuadratic B hB b (ℓ j) = eigenvalue) (x : V) :
    bilinFormLaplacian B hB b (fun y => ∑ j ∈ s, c j * Complex.exp (ℓ j y)) x =
      eigenvalue * ∑ j ∈ s, c j * Complex.exp (ℓ j x) := by
  have hF (j : κ) (_ : j ∈ s) :
      ContDiffAt ℝ 2 (fun y => c j * Complex.exp (ℓ j y)) x :=
    (contDiff_const.mul (ℓ j).contDiff.cexp).contDiffAt
  have hsum : bilinFormLaplacian B hB b (fun y => ∑ j ∈ s, c j * Complex.exp (ℓ j y)) x =
      ∑ j ∈ s, bilinFormLaplacian B hB b (fun y => c j * Complex.exp (ℓ j y)) x := by
    simp only [bilinFormLaplacian, iteratedFDeriv_fun_sum_apply hF, sum_apply]
    rw [Finset.sum_comm]
  rw [hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [bilinFormLaplacian_const_mul_exp_linear, hℓ j hj]

end Langlands.Analysis
