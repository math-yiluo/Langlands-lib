import Langlands.Representation.RealReductive.IndexTwoExtensionStatement

/-! # Whittaker normalization for a finite group of smooth automorphisms -/

open scoped InnerProductSpace Manifold ContDiff
open SemidirectProduct Langlands.Archimedean Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u h g w a

/-- The component operators act on the given smooth-vector functional by `ε`.
The smoothness of the image of each smooth vector is included. -/
def ActsOnWhittakerLine {𝔤 : Type u} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {H : Type h} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace H G]
    {A : Type a} [Group A] {φ : A →* MulAut G} (π : HilbertRepresentation.{g,w} G)
    (ℓ : smoothVectors I π.action →ₗ[ℂ] ℂ)
    (P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space)) (ε : A →* ℂˣ) : Prop :=
  ∀ (b : A) (v : smoothVectors I π.action), ∃ y : smoothVectors I π.action,
    y.val = P (inr b) v.val ∧ ℓ y = (ε b : ℂ) * ℓ v

/-- Stability and a one-dimensional continuous Whittaker space give a normalized
unitary extension. A character twist is recognized by its action on one functional. -/
def WhittakerNormalizedExtensionStatement : Prop :=
  ∀ {𝔤 : Type u} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {H : Type h} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
    {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    {A : Type a} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (φ : A →* MulAut G), (∀ b, ContMDiff I I ∞ (φ b : G → G)) →
    ∀ (π : HilbertRepresentation.{g,w} G), π.IsIrreducible → π.IsUnitary →
    (∀ b, ∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ b g) (U x)) →
    ∀ (N : Subgroup G) (χ : N →* ℂˣ),
    (∀ (b : A) (n : N), ∃ m : N, φ b n.val = m.val ∧ χ n = χ m) →
    ∀ ℓ : smoothVectors I π.action →ₗ[ℂ] ℂ, ℓ ≠ 0 → IsWhittakerFunctional I π.action N χ ℓ →
    (∀ ℓ', IsWhittakerFunctional I π.action N χ ℓ' → ∃ c : ℂ, ℓ' = c • ℓ) →
    ∃ W : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space),
      W.comp inl = π.action ∧ IsContinuousRepresentation W ∧
      (∀ p x y, ⟪W p x, W p y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (∀ ℓ', IsWhittakerFunctional I π.action N χ ℓ' → ActsOnWhittakerLine I π ℓ' W 1) ∧
      ∀ P : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space), P.comp inl = π.action →
        ∀ ε : A →* ℂˣ, ActsOnWhittakerLine I π ℓ P ε ↔
          ∀ p x, P p x = (ε p.right : ℂ) • W p x

end Langlands.Endoscopy.Real
