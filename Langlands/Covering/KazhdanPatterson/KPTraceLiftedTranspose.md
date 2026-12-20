# Transpose on a real covering group

Let `D : RealTriangularLift m G` have covering projection and let $G$ be a
topological group. Write $k(g)$ for the lifted polar factor in
`KPTraceLiftedPolar`. The map `transposeLift` is

$$
g\longmapsto k(g)^{-1}gk(g)^{-1}.
$$

It defines the homeomorphism `transposeHomeomorph`, an anti-involution
projecting to matrix transpose. It fixes the lifted positive diagonal and
acts by inversion on `D.orthogonal`, the full preimage of the orthogonal
group. This internal construction gives a transpose symmetry for studying
compact translates on a real cover.

The polar factor is equivariant for multiplication by orthogonal lifts on
both sides, so the map inverts the polar factor and is involutive. The
positive factor projects to a symmetric matrix, which gives the transpose
formula on the base. To prove that products reverse, connect each polar
factor to its original element by lifting the segment from the identity to
the positive factor and multiplying on the left by the polar factor. The
two products to be compared project to the same path by matrix transpose.
They agree at the orthogonal end by inversion and hence coincide by unique
lifting.
