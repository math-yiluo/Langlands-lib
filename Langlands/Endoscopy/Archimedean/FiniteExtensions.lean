import Langlands.Representation.RealReductive.Representation

noncomputable section

open Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

universe v w i

/-- Only finitely many inequivalent irreducible unitary representations contain a
fixed irreducible unitary representation on a finite-index normal subgroup. -/
def FiniteExtensionsStatement : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)] (σ : HilbertRepresentation.{v,w} H),
    σ.IsIrreducible → σ.IsUnitary →
    ∀ Q : Set (HilbertRepresentation.{v,i} G),
      (∀ π ∈ Q, π.IsIrreducible ∧ π.IsUnitary ∧
        ∃ j : σ.Space →L[ℂ] π.Space, j ≠ 0 ∧
          ∀ (h : H) x, j (σ.action h x) = π.action (h : G) (j x)) →
      ∃ F ⊆ Q, F.Finite ∧ ∀ π ∈ Q, ∃ π' ∈ F,
        ∃ e : π.Space ≃ₗᵢ[ℂ] π'.Space, ∀ g x, e (π.action g x) = π'.action g (e x)

end Langlands.Endoscopy.Archimedean
