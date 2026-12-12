# Fixed-group charts for the completed similitude torus

`CompletedQuadraticCoefficientChart.baseTorusEquiv` and
`CompletedQuadraticCoefficientChart.upperTorusEquiv` identify the base and upper
tori with the fixed groups of the completed integral torus level. These charts
combine the fixed-image identities of `CompletedSimilitudeTorusFixed` with the
embedding result of `SimilitudeTorusEvaluations`. For the base chart the same
evaluation occurs in every coordinate, so evaluation at the first coordinate
recovers the embedding from the single base evaluation.

`completedTwist` uses the coprime exponent from `CompletedScalarCycle` and
Bézout's identity at the unramified degree. It gives the twisting exponent
and coefficients of `KottwitzTwist`.

The paired evaluations distinguish the idempotent supported on each upper
coefficient factor. A nonzero evaluation of that idempotent equals one in
the completed field. Restricting that evaluation to the factor yields
`completedCoefficientMap`. The matrix chart recovers both diagonal
evaluations from the diagonal units and multiplier, then embeds the diagonal
tuple in the specified block Levi via `BlockShape.diagonalLevi`.
`completedMatrixChart_evalTorus` proves that this gives the actual upper
torus matrix after applying the selected coefficient map. The multiplier
chart collects the scalar evaluations in the product of completed fields.
