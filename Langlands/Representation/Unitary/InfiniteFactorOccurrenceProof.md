# Occurrence of an irreducible unitary representation of `G(F_∞)`

The module `Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof` proves
`Langlands.InfiniteFactorOccurrenceStatement.{uF, uA, uE}` as
`Langlands.infiniteFactorOccurrence`, with independent universe parameters for the number
field `F`, the ambient group `A`, and the Hilbert space `E`.

## Proof

The theorem `Langlands.infiniteFactorOccurrence_of_primaryOccurrence` takes
`Langlands.InfiniteAdelicPrimaryOccurrenceStatement.{uF, uE}` as input. For an irreducible
unitary action `π` of `A`, the restricted representation `ρ = π.comp incl` preserves inner
products and has continuous orbit maps by the hypotheses of `InfiniteFactorOccurrenceStatement`.
To apply the input theorem to `ρ`, the proof shows that the center of the commutant of `ρ`
consists of scalars.

Let `T` belong to this center. Write any `a : A` as `incl g * c` with `c` commuting with every
`incl g'`. Multiplicativity of `π` puts `π c` in the commutant of `ρ`, so `T` commutes with
`π c` by centrality. It commutes with `π (incl g) = ρ g` by membership in the commutant, hence
with their product `π a`. The unitary Schur lemma
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute` makes `T` a scalar multiple of the
identity. Thus `ρ` satisfies `Langlands.Analysis.IsPrimaryRepresentation`. This is the
commutant argument of Folland's proof of Theorem 7.17 applied to the image and centralizer in
`A`.

The theorem `Langlands.infiniteAdelicPrimaryOccurrence` supplies the input to the reduction.
It gives a subspace `W` with `Langlands.Analysis.IsIrreducibleInvariantSubspace ρ W`. This
predicate gives the required nonzero closed invariant subspace whose only closed invariant
subspaces are `⊥` and `W`.
