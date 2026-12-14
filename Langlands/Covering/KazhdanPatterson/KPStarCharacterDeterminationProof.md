# Determination by star values

`kpStarCharacterDetermination` proves
[`KPStarCharacterDeterminationStatement`](KPStarCharacterDeterminationStatement.md)
by applying the [comparison lemma](KPStarCharacterDeterminationReductionProof.md)
`nonempty_iso_of_power_lift_values` with the lifts `kpTwistedStarMap hn K H c`.
The projection identity for these lifts is `projection_kpTwistedStarMap`.

For both representations [`coverCharacterFunction`](KPCoverCharacterReduction.md)
gives functions
representing their distribution characters and realizing their character
values above regular semisimple matrices. These two properties suffice.
The conditional weighted bound in `coverCharacterFunction` is unused.
Genuineness forces each function
to vanish there whenever the lift is not good. At a good lift,
[`kpGoodRegularSupport`](KPGoodRegularSupportProof.md) gives a projected central factor times a regular
semisimple $n$th power. The star lift of that power differs from the given
element by a central element, since the kernel is central. The common star
value and the common central character give equality there as well.

The preimage of the regular semisimple set is conull, so integrating
against test functions gives equal distribution characters. Character
separation for irreducible admissible representations yields the
isomorphism, which the comparison lemma transports to genuine smooth
representations.
