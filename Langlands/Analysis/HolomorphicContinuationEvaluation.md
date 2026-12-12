# Evaluation on finite-dimensional families of holomorphic continuations

The second component of `holomorphicSolutionContinuations` is a restriction
to the continuation domain of a holomorphic function. Evaluation at a point of
that domain is a linear map on the space of pairs. For a finite-dimensional
linear family, `holomorphicContinuationEvaluation` makes this a
continuous-linear-map-valued function of the point.

The proof uses the holomorphic representative of each evaluated pair. A finite
basis of the family space expresses the operator-valued evaluation as the sum of
the basis evaluations paired with their continuous coordinate functionals.
The map taking a vector to its rank-one operator with a fixed coordinate
functional is continuous linear, so the sum is holomorphic throughout the
continuation domain.
