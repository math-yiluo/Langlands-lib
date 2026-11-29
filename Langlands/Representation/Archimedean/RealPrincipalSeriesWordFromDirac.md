# The principal-series word bound from the compact Dirac estimate

`realPrincipalSeriesWordBound_of_compactDirac` proves
`RealPrincipalSeriesWordFromDiracStatement`. It takes the quantitative compact
Dirac assertion and gives `RealPrincipalSeriesWordBoundStatement`, with the
original rank-matched inducing list, arbitrary Banach target, and compact and
Lie intertwiner. The finite set of real matrix words and the constant work
uniformly over the compact-finite vectors of that source.

`realPrincipalSeriesDegreeBound` supplies polynomial growth on the entry-degree
filtration. Use the compact profile supremum norm as a norm on the algebraic
source by injectivity of restriction. `realStandardProfileApproximation` gives
approximants commuting with the skew derivatives and having error of order
inverse scale. `polynomialFiltrationWordBound` combines these estimates by
iterating the error and summing the telescoping differences on dyadic layers.
Convergence takes place on a fixed layer for each input vector, where the
target map is norm bounded. `compactFiniteEquiv` intertwines the genuine
derivatives, so each algebraic word norm is the corresponding word seminorm in
the compact Banach model.
