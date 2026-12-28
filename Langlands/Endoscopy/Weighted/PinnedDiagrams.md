# Restricting matching diagrams to pinned central tori

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.7(1), p. 10 and I.1.10(5)–(6), pp. 13–14 describe the
central image and the torus equation in a diagram. In II.4.7, p. 308, the
map on the split centers is the restriction of a torus homomorphism.
This module gives a sufficient condition for a diagram in the coordinates
of `CentralDiagrams` to use the same central map as the logarithmic
pullback.

## The map in coordinates

Let $C,B$ be split tori with integral character coordinates indexed by
$I,J$, respectively. A matrix $D=(D_{ji})$ acts by
$\alpha\mapsto (\sum_j D_{ji}\alpha_j)_i$ on characters. This is
`pullChar D`. Transport through the two additive equivalences gives
`ShiftCoordinates.matrixPull` from `ClassQuotient`. Its split torus
homomorphism `ShiftCoordinates.matrixMap` has the prescribed pullback
by `ShiftCoordinates.matrixMap_pull`.
By `ShiftCoordinates.map_point`, this morphism takes the point of $r$
over the fixed field embedding to the point of `torusMap D r`, including
for signed exponents.

## Centrality and matching

In a `PinnedLevi` the torus map $k$ into the source pinning kills all
simple roots on pullback. Since every root lies in their integral span,
all roots take value one on the image. `central_point` applies
`splitRootKernelCenter` for the pinned connected reductive group to show
membership in the scheme center on rational points.

For the diagram with the Levi twist on the source and identity twist on
the target, `DiagramCoordinates.Restriction` asks for a map $a$ from the
first central torus to the diagram's source torus. Its composite into the
source must be the pinned inclusion after $k$. The composite through the
diagram map into the target must be the central morphism above followed
by the given target torus map and pinned inclusion. Evaluating both
equalities on the point of $r$ proves `Restriction.matches`, using the
image under $a$ as the common witness. The existence of this map in each
diagram and the underlying rationality and pinning data are inputs.
