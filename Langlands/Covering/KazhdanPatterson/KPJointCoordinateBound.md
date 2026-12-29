# Local Lipschitz bounds in projected coordinates

For a map $q$ from a topological space into a normed additive group,
`LocallyLipschitzIn q f` means that near each diagonal point $(x,x)$
there is a nonnegative real $L$ such that

$$
  \lVert f(u)-f(v)\rVert \le L\lVert q(u)-q(v)\rVert.
$$

This form of the estimate accommodates a test on a covering group
whose variation is measured in an underlying matrix algebra. The
estimate pulls back along continuous maps and is preserved by scalar
multiplication of the test.

`uniform` compares two continuous families that agree at a base
parameter. Over a compact set of auxiliary variables, both a single
constant and a single neighborhood of the parameter suffice. The proof
lets the bound increase to infinity and the parameter tend to its base
point in a product filter. Compactness extends the local estimates to
a neighborhood of the entire compact set. For `translation`, enlarge
the support of the test by all translates through a compact neighborhood
of zero. Outside this compact union both evaluations vanish for small
translations, so the estimate holds on the whole space.

Three constructions give the bound for split averages of product tests.

* `ProductAssembly.Factors.locallyLipschitzIn` lifts two nearby points
  through the open quotient homomorphism. The locally constant factor
  is fixed near the chosen lift, and its norm multiplies the bound on
  the other factor.
* `locallyLipschitzIn_units` writes the smooth local model in the chart
  of units of a real Banach algebra. The chart takes a unit to its
  underlying element. Local continuous differentiability gives the
  Lipschitz estimate there.
* `LocallyLipschitzIn.normalizedSplit` restricts both integrals to the
  compact projection of the support onto the split factor. Uniformity
  applies to the normalized integrands. Multiplicativity of the
  coordinate map separates the common split factor from the difference
  of coordinates at the identity of that factor. Its norm is bounded
  on the compact projection. Integration contributes the measure of
  this projection to the final constant.
