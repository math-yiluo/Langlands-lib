import Langlands.Representation.Unitary.IsotypicPolynomialIdentityPrimaryOccurrenceProof
import Langlands.Representation.Unitary.InfiniteAdelicIsotypicPolynomialIdentityProof
import Langlands.Representation.Unitary.InfiniteAdelicPrimaryOccurrenceStatement
import Langlands.Global.AdelicGroupPolish

/-!
# Primary unitary representations of `G(F_∞)` contain irreducible ones: proof

The theorem `Langlands.infiniteAdelicPrimaryOccurrence` proves
`Langlands.InfiniteAdelicPrimaryOccurrenceStatement` by combining
`Langlands.infiniteAdelicIsotypicPolynomialIdentity` (a compact subgroup `K` of `G(F_∞)` with
isotypic polynomial identities for every Haar measure) with
`Langlands.isotypicPolynomialIdentityPrimaryOccurrence` (isotypic polynomial identities for a
compact subgroup give irreducible subspaces of primary representations).
-/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

universe uF uE

namespace Langlands

/-- **Primary unitary representations of `G(F_∞)` contain irreducible ones.** For a number
field `F` and a connected reductive group `G` over `F`, every strongly continuous primary
unitary representation of `G(F_∞)` on a nonzero Hilbert space has a nonzero closed invariant
subspace without closed invariant subspaces other than `⊥` and itself. -/
theorem infiniteAdelicPrimaryOccurrence :
    InfiniteAdelicPrimaryOccurrenceStatement.{uF, uE} := by
  intro F _ _ G _ _ hG
  obtain ⟨K, hK, hPI⟩ := infiniteAdelicIsotypicPolynomialIdentity.{uF, uE} F G hG
  exact isotypicPolynomialIdentityPrimaryOccurrence.{uF, uE} _ Measure.haar K hK
    (hPI Measure.haar)

end Langlands
