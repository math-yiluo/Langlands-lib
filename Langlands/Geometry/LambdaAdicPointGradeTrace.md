# Categorical trace on the graded pieces of a point

Over a separably closed field \(\Omega\), `PointGradeTraceStatement`
expresses the categorical trace on a bounded constructible complex as
an alternating sum of linear traces. The grading is `pointGrade`, and
the sum runs over the given interval of cohomological degrees
\(0\le i<N\). The statement assumes finite-dimensional graded pieces
and vanishing outside that interval.

The proof uses the package decomposition of a bounded constructible
complex on the point into finitely many shifts of the unit.
The inclusion of a summand of shift \(n\) gives a nonzero class in
cohomological degree \(-n\), since the projection composed with the
inclusion is the identity of the shifted unit. Therefore all summand
shifts belong to the image of the specified interval under negation.
The monoidal inclusion preserves the trace, and
`trace_eq_pointScalar_sum` computes it in the ambient derived category.
Reindexing the sum by \(i=-n\) preserves the sign.

`trace_extendedLambdaModules` uses the ordinary trace formula for
extension of scalars and invariance under the universe lift.
`categoricalTrace_eq_lambdaTrace_range` uses this identity degreewise.
The comparison isomorphisms transport finite-dimensionality and
eventual vanishing to the graded pieces. Their intertwining equations
identify the two linear traces, and the coefficient embedding
preserves the finite alternating sum.
