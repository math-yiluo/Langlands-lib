# A finite derivative bound on compact-finite complex standard vectors

For positive rank, the underlying Banach norm of a smooth intertwiner on
the compact-finite complex standard module is bounded by a fixed finite
sum of genuine derivative seminorms in the compact Banach standard
model. The set of derivative words and the bound can depend on the
intertwiner.

The proof uses the polynomial degree filtration of the compact profiles.
Every compact-finite profile belongs to some finite degree space,
because its right translates span a finite-dimensional space and
`UnitaryFinitePolynomial` identifies such functions as polynomials in
entries and conjugate entries. The norm on the compact-finite module
is induced by its injective compact profile map.

The central kernels of `UnitaryNormalizedPeaks` define algebraic
endomorphisms by `CompactFiniteAverage`. Their outputs have degree
at most \(t^4\), and the operators also preserve every existing degree
space. The convolution commutes with compact translations. Differentiating
that identity along skew-Hermitian exponential paths yields commutation
with the directions in `ComplexStandardCompactShift`. Its right difference
bound gives the order \(1/t\) error in the original norm with one derivative.

`PolynomialFiltrationWordBound` combines these approximations with
`ComplexPrincipalSeriesDegreeBound` to obtain the finite word bound.
The smooth compact inclusion intertwines each matrix direction, so the
word norms in the filtration argument are the genuine word seminorms
in the compact Banach model.
