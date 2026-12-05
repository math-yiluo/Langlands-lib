import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Existence of meromorphic presentations of the archimedean unnormalized intertwining operators

For `F = ℝ` or `ℂ` and irreducible admissible blocks `π_i`, the standard intertwining integral
defining `M(σ, π, s) : I(π, s) → I(σπ, σs)` (Mœglin–Waldspurger 1989, §I.1, p. 607) converges
where `Re(s_i - s_j)` is large for `(i, j) ∈ inv(σ)`, and its values there are those of a
meromorphic family of `(𝔤, K)`-maps on `ℂ^m` in the compact picture. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.HarmonicAnalysis

/-- For every Haar measure `μ` on `F` and every block induction of irreducible admissible
blocks of `GL_N(F)`, `M(σ, π, ·)` for `μ` has a presentation. -/
def UnnormalizedPresentationExistenceFor (F : Type) [RCLike F] [MeasurableSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsUnnormalizedPresentation μ σ π P

/-- The existence of presentations of `M(σ, π, ·)` for `GL_N(ℝ)` and for `GL_N(ℂ)`, with the
Borel σ-algebras of `ℝ` and `ℂ`. -/
def UnnormalizedPresentationExistence : Prop :=
  UnnormalizedPresentationExistenceFor ℝ ∧ UnnormalizedPresentationExistenceFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
