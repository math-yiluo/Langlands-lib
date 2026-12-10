import Langlands.Algebra.BilinFormPolynomialLaplacian
import Langlands.Analysis.BilinFormLaplacian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-! # Evaluation of the polynomial Laplacian -/

open Function Module MvPolynomial
open scoped ContDiff

noncomputable section

namespace Langlands.Analysis

open Langlands.Algebra

section Polynomial

variable {K E ι : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup E] [NormedSpace K E] [Fintype ι] [DecidableEq ι]

/-- Evaluate the polynomial gradient in the coordinates of a finite basis,
viewed as a continuous linear functional on directions. -/
def evalPolynomialDerivativeCLM (b : Basis ι K E) (p : MvPolynomial ι K)
    (x : E) : E →L[K] K :=
  letI : FiniteDimensional K E := b.finiteDimensional_of_finite
  ∑ i, eval (b.repr x) (pderiv i p) • (b.coord i).toContinuousLinearMap

omit [DecidableEq ι] in
theorem evalPolynomialDerivativeCLM_apply (b : Basis ι K E) (p : MvPolynomial ι K)
    (x v : E) :
    evalPolynomialDerivativeCLM b p x v =
      eval (b.repr x) (directionalPolynomialDerivative b v p) := by
  rw [evalPolynomialDerivativeCLM, directionalPolynomialDerivative_apply, map_sum]
  simp only [sum_apply, smul_apply, smul_eq_C_mul, smul_eq_mul, map_mul, eval_C]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem hasFDerivAt_evalPolynomial (b : Basis ι K E) (p : MvPolynomial ι K) (x : E) :
    HasFDerivAt (fun y ↦ eval (b.repr y) p) (evalPolynomialDerivativeCLM b p x) x := by
  let : FiniteDimensional K E := b.finiteDimensional_of_finite
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : evalPolynomialDerivativeCLM b (C a) x = 0 := by
      ext v
      simp [evalPolynomialDerivativeCLM_apply]
    simpa only [eval_C, h] using hasFDerivAt_const (𝕜 := K) (x := x) a
  | add p q hp hq =>
    have h : evalPolynomialDerivativeCLM b (p + q) x =
        evalPolynomialDerivativeCLM b p x + evalPolynomialDerivativeCLM b q x := by
      ext v
      simp only [evalPolynomialDerivativeCLM_apply, add_apply, map_add]
    simp only [map_add, h]
    exact hp.add hq
  | mul_X p i hp =>
    let c : E →L[K] K := (b.coord i).toContinuousLinearMap
    change HasFDerivAt (fun y ↦ eval (b.repr y) (p * X i)) _ x
    simp only [map_mul, eval_X]
    change HasFDerivAt (fun y ↦ eval (b.repr y) p * c y) _ x
    convert HasFDerivAt.mul hp c.hasFDerivAt using 1
    ext v
    simp only [evalPolynomialDerivativeCLM_apply, Derivation.leibniz,
      directionalPolynomialDerivative_X, smul_eq_mul, map_add, map_mul, eval_C, eval_X,
      add_apply, smul_apply]
    rfl

end Polynomial

section RealPullback

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiff_evalPolynomial_comp (b : Basis ι ℂ E) (J : V →L[ℝ] E)
    (p : MvPolynomial ι ℂ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun x ↦ eval (b.repr (J x)) p) := by
  let : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const (c := a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    let c := ((b.coord i).toContinuousLinearMap.restrictScalars ℝ).comp J
    simp only [map_mul, eval_X]
    change ContDiff ℝ n (fun x ↦ eval (b.repr (J x)) p * c x)
    exact hp.mul c.contDiff

theorem fderiv_evalPolynomial_comp (b : Basis ι ℂ E) (J : V →L[ℝ] E)
    (p : MvPolynomial ι ℂ) (x v : V) :
    fderiv ℝ (fun y ↦ eval (b.repr (J y)) p) x v =
      eval (b.repr (J x)) (directionalPolynomialDerivative b (J v) p) := by
  have h := (hasFDerivAt_evalPolynomial b p (J x)).restrictScalars ℝ
  change fderiv ℝ ((fun y ↦ eval (b.repr y) p) ∘ J) x v = _
  rw [(h.comp x J.hasFDerivAt).fderiv]
  exact evalPolynomialDerivativeCLM_apply b p (J x) (J v)

theorem fderiv_fderiv_evalPolynomial_comp (b : Basis ι ℂ E) (J : V →L[ℝ] E)
    (p : MvPolynomial ι ℂ) (x v w : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ eval (b.repr (J y)) p)) x v w =
      eval (b.repr (J x)) (directionalPolynomialDerivative b (J v)
        (directionalPolynomialDerivative b (J w) p)) := by
  let F : V → ℂ := fun y ↦ eval (b.repr (J y)) p
  have hF : ContDiff ℝ ∞ F := contDiff_evalPolynomial_comp b J p
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (x := x) w)
  have h' : (fun y ↦ fderiv ℝ F y w) =
      fun y ↦ eval (b.repr (J y)) (directionalPolynomialDerivative b (J w) p) :=
    funext fun y ↦ fderiv_evalPolynomial_comp b J p y w
  rw [← fderiv_evalPolynomial_comp b J (directionalPolynomialDerivative b (J w) p), ← h',
    h.fderiv]
  simp [F]

/-- A real Laplacian acting on the restriction of a complex polynomial evaluates
the complex polynomial Laplacian in compatible bases. -/
theorem bilinFormLaplacian_evalPolynomial_comp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (coord : Basis ι ℂ E) (b : Basis κ ℝ V) (c : Basis κ ℂ E) (J : V →L[ℝ] E)
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (C : LinearMap.BilinForm ℂ E) (hC : C.Nondegenerate)
    (hJ : ∀ i, J (b i) = c i) (hBC : ∀ v w, C (J v) (J w) = (B v w : ℂ))
    (p : MvPolynomial ι ℂ) (x : V) :
    bilinFormLaplacian B hB b (fun y ↦ eval (coord.repr (J y)) p) x =
      eval (coord.repr (J x)) (bilinFormPolynomialLaplacian coord C hC c p) := by
  have hdual : ∀ i, C.dualBasis hC c i = J (B.dualBasis hB b i) := by
    have h : C.dualBasis hC c = (fun i ↦ J (B.dualBasis hB b i)) := by
      rw [LinearMap.BilinForm.dualBasis_eq_iff]
      intro i j
      rw [← hJ j, hBC, LinearMap.BilinForm.apply_dualBasis_left]
      split <;> simp
    exact congrFun h
  simp only [bilinFormLaplacian, bilinFormPolynomialLaplacian, map_sum,
    iteratedFDeriv_two_apply, Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl,
    Fin.snoc_last, fderiv_fderiv_evalPolynomial_comp, hdual, hJ]

end RealPullback

end Langlands.Analysis
