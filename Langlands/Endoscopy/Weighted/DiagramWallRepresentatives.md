# Representatives on a reflection wall

This is a derived step for the pinning calculation in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164. It relates absolute simple lifts to the point parameter used when both evaluations are one.

`WallLines` packages the additive representation and the hypotheses on its root lines and transported vector from `PairPinning`. `SingleRepresentatives` supplies commuting rank-one maps on the highest lifts, identifies their diagonal with the absolute coroots, and specifies simple representatives for the two sections before and after the change of embedding. The inner matrices use the coefficients of these same lines.

`SingleRepresentatives.parameter` forms the product of the rank-one maps. The product formula for simple lifts gives the two words, and multiplication of the diagonals gives the torus map on the tuple of coefficients. In the nonmultipliable case the highest lifts are precisely the primitive lifts. The fixed transported vector gives the coefficient equation there. The ordinary reflection identity then gives the point parameter.

For a multipliable root `FoldedRepresentatives` uses the pair of outer simple lifts in each rank-two group and the pinned symmetric square inside it. `CornerRepresentatives` uses the highest-root copy instead. The two `lift` constructions take products to obtain the corresponding matrix lifts.

`WallRepresentatives` asks for these inputs conditionally on the sign and the existence of a double. Given a based twist or its inverse and a realization of the reflection block on the highest lifts, `WallRepresentatives.parameter` proves the point parameter at sign one. It uses the single calculation when there is no double and the folded matrix calculation otherwise. In the latter case the parameter is the product of the two coefficients divided by two. The existence of the embeddings and simple representatives remains a hypothesis.
