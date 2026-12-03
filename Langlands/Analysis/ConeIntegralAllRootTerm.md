# The all-root term of a truncated cone integral

`ConeIntegralAllRootTermStatement` uses the mixed cone coordinates of
`ConeIntegralPolynomialExponential`. Each cone is indexed by the
set \(S\) of coordinates using simple-root inequalities. The other
coordinates use the displaced weight inequalities. The mixed coordinates
are required to be invertible. The alternating cutoff has bounded support
for each fixed displacement. A common linear form is strictly negative on
the inverse images of the positive standard basis vectors in every mixed
coordinate system. Equivalently, it is strictly positive on each
`coneEquiv hb S (bvec i)`, since `coneEquiv` negates the coordinates.

The all-root cone has vertex zero. Its continued integral
`allRootConeValue` uses the negative orthant formula in the negated root coordinates
and is independent of the displacement. The proposition requires the exponent
to be nonzero on each all-root cone direction. It gives a polynomial in
those coordinates and expresses the truncated integral minus the continued
all-root integral as a polynomial exponential with exponent maps
\(\lambda\circ\operatorname{conePoint}_S\) for proper \(S\). Its sum of
degree bounds plus one per summand is bounded by
\((2^{|\iota|}-1)(d+1)\), where the integrated polynomial has degree at most
\(d\).

For generic exponents, the proof uses the mixed-cone formula and displays
the coefficient of the all-root cone separately. Expansion of products
of real linear forms after translating by each vertex gives polynomials
in the displacement of bounded degree. Span induction gives the formula
for every bounded-degree polynomial. For the general exponent, add
positive scalars tending to zero times the common linear form.
All denominators are then nonzero for sufficiently small scalars. The
truncated integral is continuous under this perturbation by bounded support.
The all-root formula is also continuous by the assumed nonvanishing.
The fixed-shape polynomial-exponential limit theorem applied to their
difference gives the stated exponents from the proper cones. Wherever the
all-root integral converges in these coordinates,
`allRootConeValue_eq_integral` gives its ordinary integral.

The decomposition is derived from Arthur's alternating cone cutoff and the
cone integral formula used in Zydor's regularized period. When the exponent
is also nonzero on each proper vertex map, the proper summands contribute
zero to the purely polynomial part. This leaves the all-root formula in
that part even on a denominator hyperplane of a proper mixed cone.
[M. Zydor, *Periods of automorphic forms over reductive subgroups*, Theorem 4.1(2)–(4), p. 33](https://arxiv.org/pdf/1903.01697v2#page=33)
