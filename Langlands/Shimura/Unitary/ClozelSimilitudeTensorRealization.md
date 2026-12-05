# A similitude tensor realization with a prescribed unitary occurrence

`CentralSimpleUnitaryData.ClozelSimilitudeTensorRealization` records a
closed irreducible scalar-character summand of the similitude Hilbert
space and the equivariant tensor realization of its finite vectors.
It retains the Hecke character of the rational scalars, the exponent of
its absolute value, and the unitary normalization that acts on the
Hilbert summand. It also records two maps to the specified unitary
summand. The first is an embedding of the restricted archimedean
factor. The second is a nonzero intertwiner from the restriction of the
finite adelic factor.

`exists_clozelSimilitudeTensorRealization` assumes division data and
Harris's rank alternative. It takes the maximal compact adapted to the
actual archimedean compact and uses that same subgroup in
`exists_clozelSimilitudeSummand_projectedRestriction` and
`exists_jointAutomorphicFormsRealization`. Consequently the vector with
nonzero projected restriction lies in the domain of the equivariant
tensor isomorphism. The closed linear embedding used for the realization
has positive matrix rank because real scalar similitudes have distinct
multipliers.

`projectedUnitaryMap_ne_zero` carries nonvanishing to the tensor product.
The finite intertwiner follows by taking a slice at an archimedean
vector. Slicing at a finite vector yields a nonzero archimedean map.
The archimedean factor remains irreducible on restriction to the unitary
pair by `unitaryRestriction_irreducible`, so
`isUnitaryArchimedeanEmbedding_projectedSlice` shows that this map is an
embedding with compact and infinitesimal equivariance.

This construction combines the selection and factorizations in
`ClozelFiniteScalarRestriction`, `SimilitudeAutomorphicTensorFactors`,
`ClozelProjectedTensorOccurrence`, and `ClozelProjectedArchimedeanSlice`.
