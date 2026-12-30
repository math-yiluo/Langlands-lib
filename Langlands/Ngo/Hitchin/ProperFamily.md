# Properness from a family covering the objects over the base field

A `ProperFamily F` consists of a proper scheme $U$ over a field $k$ and
an object $\xi$ of $F$ over $U$ such that every object of $F$ over $k$ is
isomorphic to the pullback of $\xi$ by a $k$-point of $U$.
`ProperFamily.isProperStack` proves that a separated Artin stack $F$ locally
of finite type over an algebraically closed field $k$ is proper if it has
such a family. The family need not be a smooth atlas.

This is a sufficient criterion motivated by the properness step of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1,
pp. 85–86. It uses the point-space and diagonal constructions of
`Langlands.AlgebraicGeometry.Stacks`. Constructing such a family for a
particular quotient requires additional geometry.

* For a test family $\eta$ over $V$, the preimage of the image of $\xi$
is the projection of the isomorphism locus on $U\times V$
(`preimage_range`). A common refinement witnessing equality of two points
maps into this product and conversely a lift to the locus supplies a
common refinement. Separatedness makes the locus closed. The projection
is proper, so the image of $\xi$ in the stack is closed.
* On a smooth atlas locally of finite type the complement of that image
would, if nonempty, contain a $k$-point. This contradicts coverage of the
objects over $k$. Thus $U$ surjects on the topological space of $F$.
* To preserve this surjectivity under a change of base, take a point of the
new stack, forget the new base and lift its image. A common refinement
supplies a point of the fibre of $\xi$ over the given test object. The
base change isomorphism of point fibres gives a lift over the new base
(`baseChange_surjective`). This proves universal closedness by descent
from the proper scheme.
* The space of points of $F$ is compact as a continuous image of $U$.
Shrinking the smooth presentation by `finiteType_of_compact` proves
finite type and completes the proof.
