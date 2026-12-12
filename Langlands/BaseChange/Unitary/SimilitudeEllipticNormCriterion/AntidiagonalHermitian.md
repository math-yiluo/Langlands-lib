# The Hermitian form in antidiagonal coordinates

Over a field of coefficients, the form on column vectors pairs coordinate
\(i\) with the conjugate of coordinate \(n-1-i\). Testing against standard
coordinate vectors proves nondegeneracy. Reversing the index in the matrix
product and interchanging the finite sums identifies the form adjoint with the
antidiagonal matrix adjoint.

The form isometries give matrix similitudes of multiplier one. For an
isometry, the adjoint acts by the inverse linear map by nondegeneracy. The
construction transports the linear map through the matrix coordinates of
`SimilitudeModel`.

An idempotent \(e\) orthogonal to its adjoint in the regular algebra gives two
adjoint projections on the Hermitian space. If the image of \(e\) has
dimension \(k>0\), Witt extension puts the projections on the first and last
blocks of sizes \(k,k\) or \(k,n-2k,k\). The matrix of the regular element
commutes with both projections. Consequently its conjugate has zero entries
between distinct blocks. The reversal permutation is a similitude that
exchanges the outer blocks, so the resulting standard Levi is proper.

The regular algebra is a product of its residue fields. If the adjoint moves
a maximal ideal, the idempotent of that coordinate is nonzero and its
product with its adjoint is zero. Thus every maximal ideal is preserved at
an elliptic element. This is the field-case reduction used for the elliptic
norm criterion in Labesse, *Cohomologie, stabilisation et changement de base*,
Astérisque 257 (1999), Proposition 2.5.3, pp. 61–62.
