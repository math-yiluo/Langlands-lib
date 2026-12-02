import Langlands.Representation.Families.InducedTwistIrreducibilityProof
import Langlands.Representation.Families.RenardSupercuspidalFamilyFiberProof

/-!
# Renard VI.8.6 Example: endomorphisms of the induced universal supercuspidal family

This module proves `SupercuspidalFamilyEndomorphismStatement`, the first paragraph of the
Example after Renard's VI.8.6 Proposition: for an irreducible supercuspidal representation
`σ` of a rational Levi `M(F)`, every `G(F)`-equivariant `B`-linear endomorphism of the
induced universal unramified family `i_P^G(ρ_B)` is the action of an element of `B`.

The proof applies `supercuspidalFamilyEndomorphism_of_genericIrreducibility` to the proof
`genericInducedIrreducibility` of Theorem VI.8.5.
-/

universe u v

namespace Langlands.Renard.AlgebraicFamily

/-- **Renard VI.8.6 Example**, first paragraph: every `G(F)`-equivariant `B`-linear
endomorphism of the induced universal unramified family of an irreducible supercuspidal
representation is the action of an element of `B`. -/
theorem supercuspidalFamilyEndomorphism : SupercuspidalFamilyEndomorphismStatement.{u, v} :=
  supercuspidalFamilyEndomorphism_of_genericIrreducibility genericInducedIrreducibility

end Langlands.Renard.AlgebraicFamily
