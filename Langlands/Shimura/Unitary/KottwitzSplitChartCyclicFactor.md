# Cyclic field factors at semisimple norms of split charts

`SplitChartCyclicFactor` records the isomorphism from a completed-place tensor algebra
of the extension chart to a finite product of its compositum field. The geometric
place embedding gives the projection to the first coordinate. The remaining coordinates
are its Frobenius translates. Their shift and wrap formulas give the cyclic order and the
field automorphism in the last coordinate. The construction uses
`exists_cyclicCoordinates` with `factorProjection_surjective`. Both directions of
the algebra isomorphism are continuous for the canonical module topologies.

The associated general linear coordinates send an extension point to a tuple. The
ordered product of the tuple in the compositum field is associated with the same base
matrix as the original point in the tensor algebra by
`cyclicProductGLCoordinates_normAssociated_iff`. If the base matrix acts semisimply,
so does its scalar extension, and conjugation carries this property to the cyclic norm
of the ordered product. In particular this applies at every upper place for a point
associated with a geometrically semisimple base norm.
