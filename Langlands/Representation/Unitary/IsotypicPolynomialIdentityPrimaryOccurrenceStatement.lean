import Langlands.Representation.Unitary.IsotypicPolynomialIdentity
import Langlands.Representation.Unitary.PrimaryRepresentation

/-!
# Isotypic polynomial identities give irreducible subspaces of primary representations

Let `G` be a locally compact, Hausdorff, second countable topological group with a Haar measure
`μ`, and `K` a compact subgroup of `G` with `HasIsotypicPolynomialIdentities μ K`: for each
irreducible continuous unitary representation `τ` of `K`, the compressions `E_τ π(f) E_τ` to the
`τ`-isotypic subspace satisfy a standard polynomial identity of a degree independent of the
unitary representation `π`. The proposition `IsotypicPolynomialIdentityPrimaryOccurrenceStatement`
asserts that then every strongly continuous primary unitary representation of `G` on a nonzero
complex Hilbert space has a nonzero closed invariant subspace without closed invariant subspaces
other than `⊥` and itself (`PrimaryRepresentationsHaveIrreducibleSubspace`).

The criterion uses a polynomial identity on the isotypic compression algebras, uniform over
strongly continuous unitary representations, and concludes the type I property in the weak form
of `PrimaryRepresentationsHaveIrreducibleSubspace`. The identity is the one established in
steps (3) and (4) of the proof of Knapp, *Representation theory of semisimple groups*, 1986,
Theorem 8.1; Knapp derives it for all unitary representations before applying irreducibility to
bound the multiplicities of `K`-types. A polynomial identity is not a multiplicity bound: a direct
sum of `n` copies of one representation satisfies the same identities as that representation.
The module contains no proof.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands

universe uG uE

/-- **Isotypic polynomial identities give irreducible subspaces of primary representations.**

Data: a topological group `G` that is locally compact, Hausdorff and second countable, with its
Borel σ-algebra, a Haar measure `μ` on `G` and a compact subgroup `K` with
`Langlands.Analysis.HasIsotypicPolynomialIdentities μ K` for Hilbert spaces in `Type uE`.
Conclusion: `Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace G` for Hilbert spaces
in `Type uE`: every strongly continuous primary unitary representation of `G` on a nonzero complex
Hilbert space `E : Type uE` has a nonzero closed invariant subspace without closed invariant
subspaces other than `⊥` and itself. -/
def IsotypicPolynomialIdentityPrimaryOccurrenceStatement : Prop :=
  ∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G), IsCompact (K : Set G) →
    Langlands.Analysis.HasIsotypicPolynomialIdentities.{uE} μ K →
    Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{uE} G

end Langlands
