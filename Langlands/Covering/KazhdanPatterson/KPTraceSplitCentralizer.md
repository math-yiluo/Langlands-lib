# Centralizers and orbit spaces modulo the split center

Write $q$ for passage to the quotient of the adelic cover by the lift of
the positive real scalars and $P$ for `kpSplitCentreQuotientProjection`
from that quotient to the determinant-norm-one adelic group. Consider a
rational matrix $g=aI x^n$ with $x^n$ regular semisimple. Suppose that
$\sigma(g)$ is good in the adelic cover.

`kpTraceCentralizer_eq_comap` identifies the centralizer of $q(\sigma(g))$
with the inverse image by $P$ of the centralizer of the diagonal image of
$x$ in the norm-one group. `kpTraceCentralizer_map_rational` shows that
the intersection with the image of the rational subgroup maps onto the
corresponding intersection on the linear side. With open lifted levels
almost everywhere and local projections that are local homeomorphisms,
`kpTraceOrbitHomeomorph` identifies the two left quotients by these
centralizers. These statements concern the groups and quotient topologies.
They do not specify a normalization of measures.

This comparison follows from the norm-one projection calculation in
`KPSplitCentreQuotientGeometry`. Every commutator projects to a matrix of
determinant norm one. The norm-one projection thus preserves the projected
commutator, so goodness descends through $q$. Goodness identifies the
centralizer with the preimage of the projected centralizer. The projection
on rational points is the usual diagonal map. Canceling the scalar and
applying `commute_rational_pow_iff` then recovers the centralizer of $x$.
The rational image calculation in `KPSplitCentreRationalGeometry` now
gives the assertion on rational intersections. Finally the projection is
open and surjective, so `leftQuotientHomeomorphOfOpenHom` applies.
