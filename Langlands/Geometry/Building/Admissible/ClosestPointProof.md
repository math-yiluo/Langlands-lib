# Adapted pairs from closest points

`Langlands.Geometry.Building.closestPointAdapted` proves the published
`Langlands.Geometry.Building.ClosestPointAdaptedStatement`. The image of
$B(H)$ in $B(H_{\ell})$ is closed and geodesically convex
(`IsGaloisScalarExtension.closed_convex_range`). Nearest-point existence
and uniqueness give a map $P$ from the upper building to the lower
building, and the closest point $y$ to $y_1$ is $P(y_1)$.

The upper valuation is Galois invariant, since its restriction to the
maximal unramified base field is a power of the base valuation. The
norm-character comparison `characterValuationKernel_le_comap` then shows
that a lower element of trivial character valuation keeps trivial
character valuation upstairs. The base field has an element of order
$-1$, the inverse of a uniformizer.

Fix an enlarged chart $(g, x_0)$ of $G$ through the source point. Extend
its reduced coordinate to the upper source apartment and give it the
central coordinate of the upper source point. The upper adapted pair
gives an adapted target chart through $y_1$. The theorem
`IsGaloisScalarExtension.exists_adaptedChart_of_projection` turns it
into a lower adapted target chart through $(y, c')$. Its compatibility
hypothesis is `stabilizerTorus`, applied with the base field as its
own extension of degree one. This proves the adapted-chart condition
for every chart through the source point.

For the torus locus condition, choose any chart through the source point
and the resulting adapted target chart through $(y, c')$.
`IntegerValuationBuildingData.IsChartTorusMap.mem_enlargedTorusLocus`
places its base point in the enlarged torus locus of the image of the
split component.

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Lemma 14.8.3 and the preceding paragraph (printed pp. 507–508, PDF
pp. 538–539). The proof uses Proposition 1.1.20 for the closest point,
the scalar-extension formula of §7.9.2, and Lemma 14.8.1 for the
compatible lower charts. The corrected nearest-point result is in the
authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`,
PDF pp. 1–3. The Lean proof transfers the enlarged-chart normalizer
relations directly from the upper adapted pair. It identifies translates
of the closest point by a distance comparison, described in the module
`Langlands.Geometry.Building.Admissible.ClosestPoint.Chart`. The
published hypothesis that the source point is special is not used.
