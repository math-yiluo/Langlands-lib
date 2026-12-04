# Geometric genus after field extension

The geometric genus in `CurvePicardTorsionBoundStatement` uses the normalization
in the smooth locus of the reduction of the base change to the algebraic
closure. For a geometrically reduced proper scheme, this base change is reduced
and its reduction morphism is an isomorphism. The isomorphism identifies the
normalizations in their smooth loci and their arithmetic genera. This gives
`curveGeometricGenus_eq_normalization_of_geometricallyReduced`.

For a reduced proper scheme over an algebraically closed field, the base field
maps isomorphically to its algebraic closure. The resulting isomorphism of
schemes identifies the relative normalizations in the smooth loci. Their
structure morphisms form a field-extension pullback square. Arithmetic genus
is invariant under this field extension, giving
`curveGeometricGenus_eq_normalization_of_isAlgClosed`.
[Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
