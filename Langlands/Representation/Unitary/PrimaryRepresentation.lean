import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement

/-!
# Primary representations and irreducible subspaces of primary unitary representations

`IsPrimaryRepresentation π` says that the representation `π` of a group by bounded operators
on a complex normed space is *primary* (a *factor representation*): the center of its
commutant consists of the scalar multiples of the identity (Folland, *A course in abstract
harmonic analysis*, 2nd ed., §7.2, printed p. 229).

`PrimaryRepresentationsHaveIrreducibleSubspace G` says that every strongly continuous primary
unitary representation of the topological group `G` on a nonzero complex Hilbert space has a
nonzero closed invariant subspace without closed invariant subspaces other than `⊥` and
itself. Every type I group in Folland's sense (every primary representation is a direct sum of
copies of one irreducible representation) has this property.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

/-- **Primary (factor) representations.** A representation `π` of a group `G` by bounded
operators on a complex normed space `E` is primary if every bounded operator in the center of
its commutant is a scalar: every `T` that commutes with every `π g`, and with every bounded
operator commuting with every `π g`, is a scalar multiple of the identity. -/
def IsPrimaryRepresentation.{uG, uE} {G : Type uG} [Group G] {E : Type uE}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (π : G →* (E →L[ℂ] E)) : Prop :=
  ∀ T : E →L[ℂ] E, (∀ g, Commute T (π g)) →
    (∀ S : E →L[ℂ] E, (∀ g, Commute S (π g)) → Commute T S) →
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ E

/-- **Primary unitary representations contain irreducible ones.** For a topological group
`G`: for every nonzero complex Hilbert space `E : Type uE` and every representation
`π : G →* (E →L[ℂ] E)` that preserves inner products, has continuous orbit maps
`g ↦ π g x` and is primary (`IsPrimaryRepresentation π`), some subspace `W` of `E` satisfies
`IsIrreducibleInvariantSubspace π W`. -/
def PrimaryRepresentationsHaveIrreducibleSubspace.{uE, uG} (G : Type uG) [Group G]
    [TopologicalSpace G] : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (π : G →* (E →L[ℂ] E)),
    (∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y) →
    (∀ x, Continuous fun g => π g x) →
    IsPrimaryRepresentation π →
    ∃ W : Submodule ℂ E, IsIrreducibleInvariantSubspace π W

end Langlands.Analysis
