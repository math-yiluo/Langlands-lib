# Common motions split and lifts transport the wall arrangement

`heckeMotion` proves [HeckeMotionStatement](FacetHeckeMotionStatement.md).
The product decomposition comes from
[FacetHeckeMotion](FacetHeckeMotion.md). Subtracting two images eliminates
the translation part and yields a single Weyl element on differences of
positions. Its action about the base point extends to a spherical element.
Removing that element on the right leaves a translation by the displacement
of the base point.

For a lift, the action on the lattice quotients gives additive grade
isomorphisms. [FacetHeckeFiltration](FacetHeckeFiltration.md) identifies
each cut by a representative satisfying the second geometric bound modulo
a vector of strictly greater depth at the first point. The lift transports
these bounds. [FacetHeckeWalls](FacetHeckeWalls.md) recovers an occurring
root direction from the cuts of a vector supported at one relative weight.
This gives wall preservation. Applying it to the inverse as well gives
regularity in both directions and, by affinity on segments, the equivalence
of the same-alcove relations.
