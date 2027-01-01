# Rational chambers with a prescribed fixed apartment

For a twisted Levi $M$ of $X$ over a nonarchimedean local field, choose a
maximal split torus of $M$ and its composite embedding into $X$. Fix a
based action in $M$, a rational apartment metric for $X$ and a Euclidean
model of the apartment fixed by that torus action.
`ApartmentChamberGeometryStatement` asserts that `ApartmentChambers` is
inhabited for every such choice.

The flat of the frame consists of vectors mapping into the central
directions of $M$. The frame has `ChamberGeometry`, including the original
radical as a base chamber, coverage by scheme parabolics, central
contraction and the height test at every wall. Projecting a character
functional obtained by evaluating on a torus vector preserves its inner
product against every vector in the flat, using the given metric on the
torus apartment. The data include a fixed central projection of positive
period and `ProjectedChambers` identifying its heights with those of the
frame. Each chamber cocharacter is fixed by the torus action, its ambient
centralizer is represented by the given Levi map, and the scheme parabolic
and its radical represent the dynamic subgroups of this cocharacter.

This is an internal formulation of the apartment construction for rational
descent. It combines the frame and wall conditions with dynamic realization
so that a subsequent choice of compact subgroup can be shared among
several Levi charts.
