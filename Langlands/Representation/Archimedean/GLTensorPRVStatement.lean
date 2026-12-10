import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Matrix.Mul

/-!
# The component of Parthasarathy–Ranga Rao–Varadarajan in a tensor product (`𝔤𝔩_n(ℂ)`)

For finite-dimensional representations `W₁`, `W₂` of `𝔤𝔩_n(ℂ)` with highest weight vectors of
weights `μ₁`, `μ₂` (upper triangular Borel subalgebra), the tensor product `W₁ ⊗ W₂` contains
a highest weight vector of weight `dom(μ₁ + w₀μ₂)`, the dominant rearrangement of
`μ₁ + w₀μ₂` (Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to Theorem 2.1, (2.26),
printed p. 394). Here `(w₀μ₂)_p = μ₂(n - 1 - p)`.

This file states the result and does not prove it.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

open scoped TensorProduct

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- `w` is a highest weight vector of weight `μ` for the operators `ρ(X)`,
`X ∈ 𝔤𝔩_n(ℂ)`, and the upper triangular Borel subalgebra: `w ≠ 0`, `ρ(E_pq) w = 0` for
`p < q`, and `ρ(E_pp) w = μ_p w`, where `E_pq = Matrix.single p q 1`. -/
def IsHighestWeightVector {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin n) (Fin n) ℂ → Module.End ℂ W) (μ : Fin n → ℂ) (w : W) : Prop :=
  w ≠ 0 ∧ (∀ p q : Fin n, p < q → ρ (Matrix.single p q 1) w = 0) ∧
    ∀ p : Fin n, ρ (Matrix.single p p 1) w = μ p • w

/-- The action `X ↦ σ₁(X) ⊗ 1 + 1 ⊗ σ₂(X)` of `𝔤𝔩_n(ℂ)` on `W₁ ⊗ W₂`. -/
def tensorAction {n : ℕ} {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] (σ₁ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (σ₂ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₂) (X : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (W₁ ⊗[ℂ] W₂) :=
  TensorProduct.map (σ₁ X) LinearMap.id + TensorProduct.map LinearMap.id (σ₂ X)

/-- **The PRV component** (Parthasarathy–Ranga Rao–Varadarajan 1967, Corollary 1 to
Theorem 2.1, formula (2.26), printed p. 394). Let `σ₁`, `σ₂` be representations of
`𝔤𝔩_n(ℂ)` on finite-dimensional complex vector spaces `W₁`, `W₂`, with highest weight vectors
of weights `μ₁`, `μ₂`. Let `τ` be a permutation such that the real parts of
`ν_p = μ₁(τ p) + μ₂(n - 1 - τ p)` decrease, so that `ν` is the dominant rearrangement of
`μ₁ + w₀μ₂`. Then `W₁ ⊗ W₂` contains a highest weight vector of weight `ν` for the action
`σ₁ ⊗ 1 + 1 ⊗ σ₂`. -/
def PRVComponentStatement : Prop :=
  ∀ (n : ℕ) (W₁ : Type u) (W₂ : Type v) [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (σ₁ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₁)
    (σ₂ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W₂) (μ₁ μ₂ : Fin n → ℂ) (w₁ : W₁)
    (w₂ : W₂), IsHighestWeightVector σ₁ μ₁ w₁ → IsHighestWeightVector σ₂ μ₂ w₂ →
    ∀ τ : Equiv.Perm (Fin n), Antitone (fun p => (μ₁ (τ p) + μ₂ (Fin.rev (τ p))).re) →
      ∃ x : W₁ ⊗[ℂ] W₂, IsHighestWeightVector (tensorAction σ₁ σ₂)
        (fun p => μ₁ (τ p) + μ₂ (Fin.rev (τ p))) x

end Langlands.Archimedean.GLPRV
