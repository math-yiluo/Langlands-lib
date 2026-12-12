# Involution-stable matrix patterns

The construction `Langlands.Shimura.AlgebraInvolution.restrictTo` restricts a linear anti-involution to a subalgebra preserved by it. The defining identities follow under the inclusion of that subalgebra.

For matrix products, suppose an adjoint acts by conjugating entries from a partner coefficient factor, transposing, and applying a permutation of the matrix indices. The support condition is preserved if every permitted partner entry maps to a permitted entry. An excluded entry then comes from a zero partner entry, and the conjugation sends it to zero. This is the criterion in `Langlands.MatrixPattern.piSubalgebra_preserved`.

The entry projection onto diagonal matrices is multiplicative when the pattern contains no pair of opposite off-diagonal entries. Indeed, each off-diagonal summand in the product formula for a diagonal entry has a zero factor. `piDiagonalProjection_equivariant` verifies that the projection commutes with the adjoint, using injectivity of the index permutation.
