# Induction over the Levi of a signed wall

For the maximal reduction of AGIKMS v3, §§2.1–2.3, `RationalWeyl.WallData` takes the signed block pairings, an increasing maximal move, and the compact model at the given torus. The two chambers are written in a common torus frame. The placement of this frame relative to a prescribed Weyl representative is a separate issue.

The construction `boundary` cancels the crossing label. The two compatible nested pairs from `BlockPairings.nested_wall` give `left` and `right`, refinements of the same outer parabolic by `stages`. On both sides `models` derives the inner compact model from the same intersection of the chosen subgroup with the wall Levi.

The actual centralizers of the two chambers agree. Thus `change` takes the identity as representative in this frame. The subgroup `subgroup` of the target radical is cut out by the opposite source radical. `full` proves the hypotheses for `Refinement.FullRadical` using the closed complement for the common Levi and the continuous group isomorphism `BlockPairings.innerCoordinates`. In particular the inner Haar measure and the ambient quotient measure may both be formed from one measure on this subgroup, with the equality of pushforwards proved in `FullRadical.map_quotient`.
