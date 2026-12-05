# Iwasawa exponents and bounds on lower unipotent matrices

For a lower unipotent matrix with upper triangular Iwasawa factorization,
the bottom-row minors are bounded by the product of the absolute values
of the diagonal torus entries in those rows. Upper triangularity
restricts the matrix product to the trailing square block of the
triangular factor. Its determinant is the tail product, and the remaining
determinant has absolute value at most one by integrality of the compact factor.
Two minors of a lower unipotent matrix give the entry in a fixed row and
the constant one. The resulting tail products bound the entries row by row.
`glNorm_le_prod_tailHeight` uses these entry bounds with the matrix norm
estimate for the lower unipotent subgroup, which also bounds inverse entries.

`map_torus_mul_prod_tailHeight_le` uses finite Abel summation to express a
torus character times the powers of the tail products through successive
character ratios. The tail valuation sums are nonpositive, which allows the
ratios to be increased in a positive spherical majorant. The module also
computes the root values of `sphericalChar` and proves invariance under
left multiplication by diagonal units. These estimates are used for the
Gindikin–Karpelevich bound in [the decay calculation](UnnormalizedDecay.md).
