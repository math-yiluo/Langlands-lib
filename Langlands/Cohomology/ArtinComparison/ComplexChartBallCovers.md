# Relatively compact balls in regular complex charts

`complexChartBall` is the part of a regular chart lying over an open ball
in the supremum norm. The inverse chart maps a closed coordinate ball
inside its target to a compact set. This bounds the closure of the
corresponding open. Applying the same argument to two radii shows that
the smaller open has compact closure in the larger one.
`exists_complexChartBall_pair` puts such a pair in any open neighbourhood
of a point of a smooth complex scheme.

On the intersection of a finite nonempty family of these chart balls,
the coordinate differences from each center are scalar holomorphic functions. For a
compact subset of the intersection, the coordinate norm in each chart
has a uniform bound strictly below that chart's radius. The scalar hull
inequalities impose these bounds on the hull. The inverse images of the
closed balls at the smaller radii are compact subsets of the original
opens. They contain the ambient closure of the hull and place it in the
intersection. The hull is closed there by continuity of all scalar
holomorphic sections, so it equals its ambient closure and is compact.

For a compact smooth complex point space,
`exists_nestedComplexChartBallCover` chooses a pair of balls within each
prescribed neighbourhood and takes a finite subcover of the smaller
balls. It indexes both covers by the same finite ordinal.
`NestedComplexChartBallCover.closure_innerInter` puts the closure of
each inner intersection in the corresponding outer intersection.
That closure is compact because it is a closed subset of the compact
closure of any one of the inner balls in the tuple.

The chart geometry gives holomorphic convexity of the intersections for
Cartan's use of nested finite covers by relatively compact Stein opens.
[Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
