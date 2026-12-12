# Bounded real multiplication on \(L^2\)

`Langlands.Analysis.boundedRealMulL2` sends a bounded continuous real function
\(m\) to the complex-linear operator \(u\mapsto mu\) on the space of
square-integrable functions with values in a complex inner-product space. The
assignment is real-linear and the operator norm of multiplication by \(m\) is
at most \(\|m\|_\infty\).

The construction regards \(m\) as a complex \(L^\infty\) function and uses
`mulL2` from `Langlands.Analysis.GramFieldL2Realization`. The almost-everywhere
product formula gives linearity in the weight. The pointwise bound on \(m\)
and the \(L^2\) norm comparison give the operator norm estimate.

Multiplication by a real weight is symmetric. For a nonnegative weight it is
positive and its quadratic form at \(u\) is
\(\int m(x)\|u(x)\|^2\,d\mu(x)\). This form vanishes exactly when \(u\) vanishes
almost everywhere on the set where \(m\) is strictly positive.
