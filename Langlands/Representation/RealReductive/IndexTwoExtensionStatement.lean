import Langlands.Representation.RealReductive.Representation
import Langlands.BaseChange.TwistedCharacter.SemidirectTopology

/-! # Stable irreducible unitary representations of an index-two normal factor -/

open scoped SemidirectProduct

namespace Langlands.RealReductive

universe u v w s

/-- For an irreducible unitary representation stable under the second component,
an irreducible unitary extension exists. In every irreducible unitary representation
over this constituent, each isometric intertwining embedding is surjective. -/
def IndexTwoExtensionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type v} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (a : A) (_ : a ≠ 1) (_ : ∀ b : A, b = 1 ∨ b = a)
    (φ : A →* MulAut G) (_ : Continuous (φ a : G → G))
    (π : HilbertRepresentation.{u, w} G),
    π.IsIrreducible → π.IsUnitary →
    (∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ a g) (U x)) →
    (∃ ρ : HilbertRepresentation.{max u v, w} (G ⋊[φ] A),
      ρ.IsIrreducible ∧ ρ.IsUnitary ∧ ∃ e : π.Space ≃ₗᵢ[ℂ] ρ.Space,
        ∀ g x, e (π.action g x) = ρ.action (SemidirectProduct.inl g) (e x)) ∧
    ∀ ρ : HilbertRepresentation.{max u v, s} (G ⋊[φ] A),
      ρ.IsIrreducible → ρ.IsUnitary → ∀ j : π.Space →ₗᵢ[ℂ] ρ.Space,
        (∀ g x, j (π.action g x) = ρ.action (SemidirectProduct.inl g) (j x)) →
        Function.Surjective j

end Langlands.RealReductive
