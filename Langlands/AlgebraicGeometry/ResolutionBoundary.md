# Density from the boundary of a resolution

`SmoothLocusResolution.ofBoundaryDimension` takes a proper morphism
to a scheme locally of finite presentation over a field. It assumes
that the source is smooth over the field, that the morphism restricts
to an isomorphism over the smooth locus, and that every stalk outside
the inverse image of the smooth locus has nonzero Krull dimension.

The source is reduced because its stalks are domains by smoothness over the
field. Mathlib identifies its stalk at each generic point of an irreducible
component as a field. These stalks have Krull dimension zero, so every generic
point lies over the smooth locus. Their closures cover the source, which
gives the density needed for `SmoothLocusResolution`.

The dimension condition applies to a boundary specified by local parameters.
At each point on such a boundary there is at least one boundary component,
and its defining parameter occupies an index of a regular system of
parameters. The number of parameters is the Krull dimension of the stalk.
