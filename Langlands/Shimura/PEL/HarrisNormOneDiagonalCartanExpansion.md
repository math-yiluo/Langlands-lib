# Character expansions in a prescribed diagonal Cartan basis

`HarrisNormOneDiagonalCartanExpansionStatement` takes a regular tempered
character with the specified inverse central character and a Haar measure on
the norm-one group. The parameters map linearly into a commuting subspace of
the norm-one matrix Lie algebra. The family of exponentials has a fixed
translate commuting with the Lie parameters and a fixed complex basis
diagonalizing all its points. From any regular base point the statement
obtains families of exponents for the different coordinate directions.
On each open preconnected regular parameter domain the character weighted by
the product of the diagonal Vandermonde determinants is a finite linear
combination of products of coordinate monomial exponentials.

The proof uses the affine slice map from `harrisNormOneGlobalCartanParameters`
and applies `harrisNormOneCartanCoordinateExpansion` in the prescribed basis.
The slice eigenvalues agree entry by entry with the supplied diagonal
coordinates, since both describe the same matrix in that basis.
`norm_diagonal_profile` expresses the norm of the resulting profile as the
character norm times the square root of the absolute Weyl discriminant.
