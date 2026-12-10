# A distinguished coordinate in an exponential-polynomial expansion

`HeadCoordinateExpansionStatement` rewrites a finite sum of products of the
coordinate monomial exponentials `PolyExpLimit.mono` by collecting the terms
with the same index in the first coordinate. The coefficient of each
one-variable factor is a continuous exponential polynomial in the remaining
coordinates. The complex exponent and the polynomial degree together
determine its index.

The proof splits each product and reindexes the sum using `Fin.consEquiv`.
Within a fixed exponent, `PolyExpLimit.card_filter_lt_of_lt` shows that the
degree strictly increases with the index.

`exponentialPolynomial_bound_of_nonpositive` concerns a finite expansion with
continuous coefficient functions on a phase space. When the coefficients of
all positive real exponents vanish at the phases under consideration, it
bounds the norm by \(M(1+t)^n\) for \(t\geq 0\) and for those phases in a fixed
compact set. The sum of the coefficient norms is bounded there. Every active
exponential has norm at most one, and the sum of the degrees bounds each
individual degree.

These are finite-sum consequences of the monomial basis used in
`PolynomialExponentialLimitOneDim` and the product expansion in
`CoordinateODEExpansion`.
