import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionStatement

/-! # Finite-index unitary restriction on a complete inner product space -/

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The finite-index irreducible constituent criterion for unitary representations on a
complete inner product space. Completeness gives orthogonal projection onto closed
subspaces. -/
def FiniteIndexUnitaryRestrictionCompleteStatement [CompleteSpace E] : Prop :=
  FiniteIndexUnitaryRestrictionStatement (G := G) (E := E)

end Langlands.Archimedean
