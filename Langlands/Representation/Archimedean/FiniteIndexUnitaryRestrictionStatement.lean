import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Irreducible constituents of unitary restriction at finite index -/

set_option autoImplicit false

namespace Langlands.Archimedean

open scoped InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Restriction of an irreducible unitary Hilbert action to a subgroup of finite
index contains a closed irreducible Hilbert action. -/
def FiniteIndexUnitaryRestrictionStatement : Prop :=
  have := ‹CompleteSpace E›;
  ∀ [TopologicalSpace G] (H : Subgroup G) [Finite (G ⧸ H)] (π : G →* (E →L[ℂ] E)),
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) → IsTopologicallyIrreducible π →
    ∃ (M : Submodule ℂ E) (_ : IsClosed (M : Set E))
      (hM : ∀ (h : H) (x : M), π (h : G) x ∈ M),
      IsTopologicallyIrreducible (invariantSubmoduleRepresentation (π.comp H.subtype) M hM)

end Langlands.Archimedean
