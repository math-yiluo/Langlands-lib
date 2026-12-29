# Endoscopic class correspondence from a triplet

`MatrixCorrespondenceStatement` assembles the geometric construction of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5–8, pp. 8–12, in the matrix and pinned coordinates used by
simultaneous transfer.

## Input and realization

Take geometric Galois pinning data over the algebraic closure of a field
of characteristic zero and a triplet with these data. The projection from
the topological group $W$ to the absolute Galois group is continuous, has
dense image and satisfies `FiniteWeilDescent`. The latter condition lets
finite actions with open kernel factor through finite Galois groups.

There is a matrix chart with closed extension, and the triplet class has a
cocycle representative. For every representative and every endoscopic datum
of its matrix cocycle, the conclusion supplies a quasi-split group $H$ with
a rational splitting. For any geometric pinning data on $H$ there is a
closed realization of its dual with image the connected endoscopic dual.
The extension has individual lifts implementing the prescribed pinned
action. A matrix norm exists for this realization.

## Classes and rational points

For every such norm the chart has Weyl compatibility and a Galois square
at every field automorphism over the base. The norm restricts to a map of
geometric centers. This induces the endoscopic space $U$ as a contracted
product with descent. The image relation is independent of the choice of
pinned origin in the sense of `SpaceNorm.Independent`, and `Coordinates`
compares it with the geometric chart. On the loci preserving a Borel pair,
its fibers over target points are single geometric conjugacy classes. The
relation is invariant under target conjugation, detects the relative strong
locus and is Galois equivariant.

The geometric space has a fixed point exactly when it admits a restriction
to a rational bitorsor in the sense of `EndoscopicSpace.Restricts`. At
each fixed point there is a geometrically inner twist of $H$ over the base
and rational norm data satisfying `SpaceNorm.AtFixed`. This last assertion
is conditional on a fixed point. Geometric matching alone does not assert
existence of rational representatives.
