# Open restrictions of Borel–Moore sections and unit counits

The restriction of a Borel–Moore section along an open immersion uses
exceptional pullback. `BorelMooreSection.restrict_comp` combines the
composition isomorphisms for the unit and the dualizing complex with
naturality of exceptional pullback.

For an open immersion \(j\), `openUnitCounit` is the map \(j_!\mathbf{1}
\to \mathbf{1}\) obtained from the transported adjunction \(j_! \dashv j^*\)
and the pullback isomorphism on the unit. The lemma
`openUnitCounit_eq_exceptionalCounit` identifies it with the counit of
\(j_! \dashv j^!\) under the exceptional pullback isomorphism on the unit.

`OpenUnitCounitBaseChangeStatement` asserts compatibility of this morphism
with pullback along a cartesian square with open vertical maps. The proof
first compares the transported counits using the open immersion
compact-support exchange and the counit identity for its mate. Naturality
of exchange and of the counit then moves the unit isomorphisms through the
comparison. The two compositions of pullback on the unit agree by
monoidal functoriality and the commutativity of the square.
