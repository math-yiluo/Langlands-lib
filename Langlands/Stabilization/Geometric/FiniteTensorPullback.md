# Finite Hecke tests under pullback by a central extension

The extra map of `tensorChangeOfPullback` in `UnipotentTensorPullback`
composes a test at the added places with the projection of a global
central extension. To use measured orbital integrals on the common group
as in `MeasuredGeneratorTransport`, the composite must belong to the
finite Hecke space. This is a consequence of the topology of the localized
quotient maps and compatibility of the specified central tori.

## Compact lifting

Let $q:H\to G$ be the extension and $W$ a finite set of places. The
map `projectPoint` on the disjoint union of component products is
surjective by bijectivity on local component indices and surjectivity
of each `pointsAt`. On each component product it is an open map by
the open mapping theorem for continuous surjective homomorphisms from
sigma-compact groups to locally compact Hausdorff groups. Each source
component product is locally compact and second countable. The open
inclusions of components give openness on the whole space.

Given a compact set downstairs, cover it by images of interiors of
compact neighborhoods upstairs. A finite subcover yields a finite union
of compact sets whose image contains the given set. This proves
`compact_projectPoint`.

## Support modulo the specified tori

Write $Y$ and $Z$ for the tori upstairs and downstairs. `ReflectsTorus`
means that every componentwise preimage of the embedded $Z$-points is
in the embedded $Y$-points. If these tori are kernels of extensions
$u:H\to Q$ and $v:G\to Q$ with $u=vq$ on the points under consideration,
`reflectsTorus_of_triangle` proves this inclusion by `pointsAt_ker`.

For a finite Hecke test downstairs, choose a compact set meeting each
$Z$-orbit of its closed support and take a compact lift. By continuity
of `projectPoint` the closed support of the composite maps into the
closed support downstairs. Hence a translate of each projected support
point belongs to the image of the compact lift. Its lift is in the same
component as the original point by injectivity on indices. Their ratio
projects into $Z$, so `ReflectsTorus` gives a $Y$-translate in the compact
lift. Local constancy follows by continuity of the projection.

`finiteHecke_pullback` assumes the inverse central character law for the
composite. For `preservesFinite_tensorChangeOfPullback` this law follows
from membership in the target product test space, already required in the
construction of the tensor change. The result gives `PreservesFinite`
under the torus inclusion at the added places.
