import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.QuadraticPolynomial
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TraceSymbol

/-! # The trace Casimir on polynomial evaluations -/

noncomputable section

open Finset MvPolynomial Langlands.LinearLieGroup
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

/-- The algebra of smooth complex-valued functions on a real normed space. -/
def smoothFunctions (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subalgebra ℂ (E → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' hf hg := by
    change ContDiff ℝ ∞ _ at hf hg ⊢
    exact hf.mul hg
  add_mem' hf hg := by
    change ContDiff ℝ ∞ _ at hf hg ⊢
    exact hf.add hg
  algebraMap_mem' c := by
    change ContDiff ℝ ∞ fun _ : E => c
    exact contDiff_const
  zero_mem' := by
    change ContDiff ℝ ∞ fun _ : E => (0 : ℂ)
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ fun _ : E => (1 : ℂ)
    exact contDiff_const

variable {ι : Type*} [Fintype ι] {n : ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "S" => smoothFunctions A

private theorem smooth_contDiff (f : S) : ContDiff ℝ ∞ f.val := f.property

private theorem smooth_diff (f : S) (M : A) : DifferentiableAt ℝ f.val M :=
  (smooth_contDiff f).differentiable (by simp) M

/-- Invariant differentiation as a complex derivation of smooth functions. -/
def smoothInvariantDeriv (X : A) : Derivation ℂ S S where
  toLinearMap :=
    { toFun := fun f => ⟨leftInvariantDeriv X f.val, contDiff_leftInvariantDeriv X
          (smooth_contDiff f)⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext M
        change leftInvariantDeriv X (f.val + g.val) M = _
        simp only [leftInvariantDeriv, fderiv_add (smooth_diff f M) (smooth_diff g M)]
        rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext M
        change leftInvariantDeriv X (fun N => c * f.val N) M = c * leftInvariantDeriv X f.val M
        rw [leftInvariantDeriv, fderiv_const_mul (smooth_diff f M), leftInvariantDeriv]
        rfl }
  map_one_eq_zero' := by
    apply Subtype.ext
    funext M
    change leftInvariantDeriv X (fun _ => 1) M = 0
    simp [leftInvariantDeriv]
  leibniz' := by
    intro f g
    apply Subtype.ext
    funext M
    change leftInvariantDeriv X (f.val * g.val) M =
      f.val M * leftInvariantDeriv X g.val M + g.val M * leftInvariantDeriv X f.val M
    simp [leftInvariantDeriv, fderiv_mul (smooth_diff f M) (smooth_diff g M)]

@[simp]
theorem smoothInvariantDeriv_val (X : A) (f : S) :
    (smoothInvariantDeriv X f).val = leftInvariantDeriv X f.val := rfl

private def smoothEval (M : A) : S →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : A => ℂ) M).comp (smoothFunctions A).val

@[simp]
private theorem smoothEval_apply (M : A) (f : S) : smoothEval M f = f.val M := rfl

variable {τ : Type*}

private theorem smoothEval_aeval (M : A) (f : τ → S) (Q : MvPolynomial τ ℂ) :
    smoothEval M (aeval f Q) = eval (fun a => (f a).val M) Q := by
  rw [MvPolynomial.comp_aeval_apply]
  rfl

/-- Evaluating a polynomial on smooth inputs produces a smooth function. -/
theorem contDiff_eval_smooth (f : τ → A → ℂ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (Q : MvPolynomial τ ℂ) : ContDiff ℝ ∞ (fun M => eval (fun a => f a M) Q) := by
  let x : τ → S := fun a => ⟨f a, hf a⟩
  have he : (aeval x Q).val = fun M => eval (fun a => f a M) Q :=
    funext fun M => smoothEval_aeval M x Q
  rw [← he]
  exact smooth_contDiff (aeval x Q)

variable [DecidableEq ι] (p : ι → ℕ)

local notation "J" => (ι × Fin n × Fin n) × Bool
local notation "X[" d "]" => (direction p d.1 d.2 : A)
local notation "D[" d "]" => leftInvariantDeriv (X[d])

/-- The symmetric product of first derivatives in the trace Casimir. -/
def derivativePair (F H : A → ℂ) (M : A) : ℂ :=
  ∑ d : J, squareWeight p d.1 • (D[d] F M * D[d] H M)

theorem derivativePair_comm (F H : A → ℂ) (M : A) :
    derivativePair p F H M = derivativePair p H F M := by
  unfold derivativePair
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

private theorem eval_quadraticDerivation (f : S) (M : A) :
    smoothEval M (quadraticDerivation (fun d : J => smoothInvariantDeriv (X[d]))
      (fun d : J => algebraMap ℂ S (squareWeight p d.1 : ℂ)) f) = operator p f.val M := by
  simp [quadraticDerivation, operator, RCLike.real_smul_eq_coe_smul (K := ℂ)]

variable [Fintype τ]

/-- The Casimir on a polynomial of smooth functions, expanded through the operator and its
first-derivative products on the inputs. -/
theorem operator_eval_smooth (f : τ → A → ℂ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (Q : MvPolynomial τ ℂ) (M : A) :
    operator p (fun N => eval (fun a => f a N) Q) M =
      (∑ a, eval (fun b => f b M) (pderiv a Q) * operator p (f a) M) +
        ∑ a, ∑ b, eval (fun c => f c M) (pderiv b (pderiv a Q)) *
          derivativePair p (f a) (f b) M := by
  let x : τ → S := fun a => ⟨f a, hf a⟩
  let D (d : J) := smoothInvariantDeriv (X[d])
  let w (d : J) := algebraMap ℂ S (squareWeight p d.1 : ℂ)
  have hx (P : MvPolynomial τ ℂ) : (aeval x P).val = fun N => eval (fun a => f a N) P :=
    funext fun N => smoothEval_aeval N x P
  have hD (g : S) : (quadraticDerivation D w g).val M = operator p g.val M :=
    eval_quadraticDerivation p g M
  have hxa (a : τ) : (x a).val = f a := rfl
  have h := congrArg (smoothEval M) (sum_weighted_derivation_sq_aeval D w x Q)
  simpa only [map_add, map_sum, map_mul, w, AlgHom.commutes, Algebra.algebraMap_self_apply,
    smoothEval_apply, hD, hx, hxa, D, smoothInvariantDeriv_val, derivativePair,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] using! h

/-- The first-derivative product with a polynomial in the left input. -/
theorem derivativePair_eval_smooth (f : τ → A → ℂ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (Q : MvPolynomial τ ℂ) {H : A → ℂ} (hH : ContDiff ℝ ∞ H) (M : A) :
    derivativePair p (fun N => eval (fun a => f a N) Q) H M =
      ∑ a, eval (fun b => f b M) (pderiv a Q) * derivativePair p (f a) H M := by
  let x : τ → S := fun a => ⟨f a, hf a⟩
  let D (d : J) := smoothInvariantDeriv (X[d])
  let w (d : J) := algebraMap ℂ S (squareWeight p d.1 : ℂ)
  have hx (P : MvPolynomial τ ℂ) : (aeval x P).val = fun N => eval (fun a => f a N) P :=
    funext fun N => smoothEval_aeval N x P
  have h := congrArg (smoothEval M) (sum_weighted_derivation_aeval_mul D w x Q ⟨H, hH⟩)
  simpa only [D, w, map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply,
    smoothEval_aeval, smoothEval_apply, smoothInvariantDeriv_val, hx, x, derivativePair,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] using! h

end Langlands.RealReductive.UnitaryCasimir
