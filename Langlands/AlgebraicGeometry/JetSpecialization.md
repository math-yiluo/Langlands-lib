# Specialization at fixed polynomial order

These statements give a test for local closedness in affine jet space.
The motivation is the local closedness assertion in Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Theorem 8.2.2(1), p. 19. In that
application the polynomial is a discriminant. The valuation-ring criterion
is an auxiliary formulation for this approach, independent of the
smoothness argument in §11.

For a field $k$, a polynomial $D$ over $k$ in coordinates indexed by $J$,
and $d<N$, `orderLocus N D d` is cut out by the vanishing of the jet
polynomials of $D$ in degrees below $d$ and the nonvanishing of the one in
degree $d$. `OrderLocusStatement` asserts that this subset is locally
closed and that membership of the point of a truncated arc over any field
extension is equivalent to the evaluated series having order exactly $d$.

`ValuativeClosedStatement` concerns finite $J$. Let $S$ be a constructible
subset of the length-$N$ jet scheme and $Z$ a locally closed subset
containing $S$. Suppose that for every valuation ring $R$ of an
algebraically closed field $K$, every map $k\to R$, and every tuple of
jet coordinates in $R$, the following implication holds. If the jet over
$K$ gives a point of $S$ and the reduced jet over the residue field of
$R$ gives a point of $Z$, then that reduced jet gives a point of $S$.
The conclusion is that $S$ is closed in $Z$, and hence locally closed in
the jet scheme. The test uses fields in the maximum of the universe levels
of $k$ and $J$, which accommodates algebraic closures of residue fields of
points of the jet scheme.
