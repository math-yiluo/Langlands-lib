# The generic segment diagram

The proof first obtains the square-integrable segment diagram from
`squareIntegrableSegmentDiagramReduction` using `normalizedCocycle`, `temperedHolomorphy`,
`unlinkedSpehPair` and `langlandsQuotientImage`.

It then applies `genericSegmentDiagram_of_squareIntegrable` to the normalized cocycle
relation, tempered holomorphy and the square-integrable segment diagram.

The reduction refines each generic block into square-integrable factors. It compares
the ranges of the reversal after the first permutation and the operator for the
composite permutation. It also factors the reversal through the induced representation
of the segment images by a surjection followed by an injection. The cleared cocycle
identities and the range comparison give the holomorphic descent of the remaining
operators. Evaluating the resulting identities gives commutativity, the common image
at the specified parameter and nonvanishing of the descended operator.

This proves the Proposition in §I.11 of Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, Ann. Sci. ÉNS 22 (1989), printed pp. 640–641. The comparison by refinement
appears in the proof on pp. 641–643.
