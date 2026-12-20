# Change of frame for the regular cameral norm

A lift $l$ of a test scheme over the regular locus to a scheme over the
split cameral cover determines a toral coordinate and an outer frame.
`RegularTorusFrame.ofLift` packages these two maps. They restrict along
morphisms of tests by `ofLift_restrict`.

The split action is a left action. The frame operation `move` is a right
action in the conventions of the regular torus chart. In `ofLift_move`,
if the second lift has image obtained by the left action of $g^{-1}$
on the first image, its frame is the first frame moved by $g$. The proof
uses the two coordinate identities `act_frame` and `act_toral` from
`SplitCameralPairProof`. The change law for the deck sections rewrites
the Weyl coordinate at the new outer frame in the old frame.

Suppose a finite group acts compatibly on the lifting scheme through a
homomorphism to the extended Weyl group, and the chart respects the deck
sections. In `UnitRestriction.normAt_move` the cocharacter representation
is the restriction of `cameralRepresentation`. Moving the lift by $k$
permutes the factors of the product in `deckNorm_move`. By
`cameralRepresentation_dual`, the resulting value on a character is the
old value on the character transformed by the inverse image element
$\iota(k)^{-1}$ in the extended Weyl group. The chart transforms by
exactly this rule. Injectivity of the chart gives equality of the two
centralizer sections on the test scheme.

This is the frame comparison for the norm from an induced torus in Ngô,
*Fibration de Hitchin et endoscopie*, Lemma 6.6, pp. 30–32, as used for
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73. The comparison is for a single constant deck element.
