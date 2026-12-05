import Langlands.AbelianScheme.ComplexRiemannStatement

/-! # Projective embedding of a polarized complex torus by theta functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.AbelianScheme

/-- Lefschetz's embedding theorem for a complex torus `ℂ^d / Λ` with an integral Riemann form,
written on the universal cover `ℂ^d`. There are entire functions `θ₀, …, θ_N` on `ℂ^d` without
common zero such that `θ z` and `θ w` are proportional exactly when `z - w ∈ Λ`, and such that
the derivative of `θ` at `z` sends no nonzero vector into the line spanned by `θ z`. In other
words, `z ↦ [θ z]` induces an injective holomorphic immersion of `ℂ^d / Λ` into projective
`N`-space. -/
def ComplexTorusThetaEmbeddingStatement : Prop :=
  ∀ (d : ℕ) (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ComplexRiemannForm Λ →
    ∃ (N : ℕ) (θ : (Fin d → ℂ) → Fin (N + 1) → ℂ),
      Differentiable ℂ θ ∧ (∀ z, θ z ≠ 0) ∧
      (∀ z w, (∃ c : ℂ, θ w = c • θ z) ↔ z - w ∈ Λ) ∧
      ∀ (z v : Fin d → ℂ) (c : ℂ), fderiv ℂ θ z v = c • θ z → v = 0

end Langlands.AbelianScheme
