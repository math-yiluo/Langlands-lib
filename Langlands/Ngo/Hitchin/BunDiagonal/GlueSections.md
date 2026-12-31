# Gluing sections from coordinates

For a change of parameter `a`, `Change.glue` takes chart points over the
new ring agreeing on all pairwise overlaps. It constructs a section over
the changed parameter whose coordinates recover the given points.
`read_ext` proves that the section is determined by its coordinates.

The source has a cover by the spectra of the rings of functions on the
preimages of the curve charts. On each spectrum, convert a chart point to
a map of rings using the product identification. Apply `Spec` and the open
immersion of the corresponding target chart. The structure map identity
shows that the resulting local morphism lies over `a.u`.

Restriction on functions corresponds to the open immersion of an intersection.
The formula for restricting points in a pushout square therefore identifies
both restricted morphisms when the points agree on the intersection. To
apply the gluing theorem for the cover, factor its pairwise fiber products
through the spectra for the intersections by the range criterion for open
immersions. After gluing, the coordinate identities follow by cancelling
the target open immersions and using faithfulness of `Spec`. Equality of
coordinates in turn implies equality after precomposition by each cover
map, hence equality globally.
