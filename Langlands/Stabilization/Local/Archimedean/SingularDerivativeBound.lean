import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Uniform bounds from derivative bounds with a singular factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.8.1, Lemma,
printed pp. 1111–1112, recalling Arthur, *Parabolic transfer for real groups*, Lemma 6.2: on the
closed unit ball `B` of `V = ℝⁿ` with the hyperplanes `lᵢ = 0` removed, if every
constant-coefficient derivative `D'φ` of a smooth function `φ` is bounded by
`c(D') ∏ᵢ |lᵢ|^{-q}` with one exponent `q`, then every `Dφ` is bounded on `B ∩ V_reg` by a finite
sum `c(D₁) + ⋯ + c(Dₘ)`, with `D₁, …, Dₘ` depending only on `D` (and `q`, `lᵢ`). -/

noncomputable section

set_option autoImplicit false

open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean

variable {n : ℕ}

/-- The partial derivative `∂/∂xⱼ` of a complex-valued function on `ℝⁿ`. -/
def euclideanPartial (j : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- The monomial operator `∏ⱼ (∂/∂xⱼ)^{mⱼ}`. -/
def euclideanMonomialOperator (m : Fin n →₀ ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  (List.finRange n).foldr (fun j ψ => (euclideanPartial j)^[m j] ψ) φ

/-- The constant-coefficient differential operator `D(∂/∂x₁, …, ∂/∂xₙ)` attached to a complex
polynomial `D`; every element of `Diff_cst(ℝⁿ)` is of this form. -/
def constantCoefficientOperator (D : MvPolynomial (Fin n) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x => ∑ m ∈ D.support, D.coeff m * euclideanMonomialOperator m φ x

/-- Mœglin–Waldspurger IX.8.1, Lemma (Arthur, *Parabolic transfer for real groups*, Lemma 6.2):
let `l₁, …, l_k` be nonzero linear forms on `ℝⁿ`, `V_reg` the complement of their kernels and
`B` the closed unit ball. For every `q ∈ ℕ` and every constant-coefficient operator `D` there are
constant-coefficient operators `D₁, …, Dₘ` such that, for every `c : Diff_cst(ℝⁿ) → ℝ_{≥0}` and
every smooth `φ` on `V_reg` with `|D'φ(v)| ≤ c(D') ∏ᵢ |lᵢ(v)|^{-q}` for all `D'` and all
`v ∈ B ∩ V_reg`, one has `|Dφ(v)| ≤ c(D₁) + ⋯ + c(Dₘ)` for all `v ∈ B ∩ V_reg`. -/
def SingularDerivativeBoundStatement : Prop :=
  ∀ (n k : ℕ) (l : Fin k → Module.Dual ℝ (EuclideanSpace ℝ (Fin n))), (∀ i, l i ≠ 0) →
  ∀ (q : ℕ) (D : MvPolynomial (Fin n) ℂ),
  ∃ Ds : List (MvPolynomial (Fin n) ℂ),
  ∀ c : MvPolynomial (Fin n) ℂ → ℝ, (∀ D', 0 ≤ c D') →
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ {v | ∀ i, l i v ≠ 0} →
    (∀ (D' : MvPolynomial (Fin n) ℂ) (v : EuclideanSpace ℝ (Fin n)),
      v ∈ Metric.closedBall 0 1 → (∀ i, l i v ≠ 0) →
      ‖constantCoefficientOperator D' φ v‖ ≤ c D' * ((∏ i, |l i v|) ^ q)⁻¹) →
    ∀ v : EuclideanSpace ℝ (Fin n), v ∈ Metric.closedBall 0 1 → (∀ i, l i v ≠ 0) →
      ‖constantCoefficientOperator D φ v‖ ≤ (Ds.map c).sum

end Langlands.Stabilization.Local.Archimedean
