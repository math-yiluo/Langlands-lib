# The analytic atlas on identity-test points of smooth schemes

Let `K` be a complete nontrivially normed field and `X` a scheme over `Spec K`
whose structure morphism is smooth of relative dimension `n`. Its
identity-test points `RationalPoint K X`, with the scheme-chart topology
`rationalSchemeTopology K X`, receive an analytic manifold structure modelled
on `Fin n → K`.

`rationalPointsHomeomorph` identifies these points with the rational points
of the associated algebraic space `(schemeToSpace _).obj X`, carrying the
étale-chart topology. It composes `rationalSchemePointHomeomorph` with the
inverse of the scheme comparison `schemeRingPointsEquiv`, which
`isHomeomorph_schemeRingPointsEquiv` shows to be a homeomorphism. Completeness
supplies the henselian hypothesis through `completeHenselianValuedField`.
`isSmoothPureDimensional_scheme` places the space in the family
`IsSmoothPureDimensional K n`, so it carries the charts
`smoothSpaceChartedSpace` of Conrad's Proposition 5.4.

`smoothSchemePointCharts` pulls these charts back along the homeomorphism with
`Langlands.Geometry.Manifold.pullbackChartedSpace`.
`smoothSchemePointIsManifold` is the resulting analytic manifold property, and
`rationalPointsDiffeomorph` is the comparison, now an analytic
diffeomorphism. `rationalPointsDiffeomorph_naturality` expresses
postcomposition by a scheme morphism through the algebraic-space point map.

- `contMDiff_rationalSchemePointsMap` proves that postcomposition by any
  morphism between smooth schemes of relative dimensions `n` and `m` is
  analytic, using `contMDiff_ringPointsMap`.
- `isLocalDiffeomorph_rationalSchemePointsMap` uses
  `isLocalDiffeomorph_ringPointsMap` to show that an étale morphism between
  smooth schemes of the same relative dimension is a local analytic
  diffeomorphism on points.
- `smoothAffineRationalPointDiffeomorph` identifies the identity-test points
  for affine `X` with `RingPoint K X K` carrying the regular atlas
  `smoothAffineChartedSpace`, through `affineSchemePointDiffeomorph`. The
  apply lemma identifies the underlying map with `rationalPointEquiv`.

This is an internal construction transporting the published analytic
structure of Conrad's Proposition 5.4 to the identity-test carrier. See
Brian Conrad, *Weil and Grothendieck approaches to adelic points*, printed
p. 15 and the final proof paragraph on p. 16. Literature ID
`conrad-2011-weil-grothendieck-adelic-points`, SHA-256
`fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`.
