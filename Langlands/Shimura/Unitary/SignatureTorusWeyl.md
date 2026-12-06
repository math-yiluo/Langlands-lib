# The diagonal torus normalizer of a signature unitary group

For the Hermitian form on `Fin n` with signs determined by `j.val < r`,
`signatureDiagonalTorus n r` is the subgroup of diagonal points in
`signatureUnitary n r`. The homomorphism `signatureNormalizerPermutation n r`
records how an element of its normalizer permutes the coordinate lines. If the
permutation is `w`, the entry in row `i` and column `j` is nonzero exactly when
`i = w j`. Conjugation of a complex invertible diagonal matrix with diagonal
entries `a` gives the diagonal matrix with entries `a ∘ w.symm`.

The support calculation starts with a nonzero determinant term, which selects one
nonzero entry in each row and column. The normalizer takes the diagonal
reflection at a given coordinate to a diagonal matrix. If a row has a nonzero
entry in the reflection's column, the conjugation relation forces the
corresponding diagonal entry of the conjugate to be `-1`. Any other nonzero
entry in that row would force it to be `1`. This gives the asserted support.

The Hermitian equation in column `j` then relates the signs at `j` and at
`w j` by the squared modulus of the sole nonzero entry. Thus `w` preserves
the signature blocks. Conversely, the permutation matrix of any
block-preserving permutation is unitary for the form and normalizes the
diagonal torus. The kernel consists of the diagonal unitary matrices, so
`signatureDiagonalWeylEquiv` identifies the quotient of the normalizer by
the diagonal torus with the range of the coordinate permutation action.

These are coordinate matrix results for the standard signature form.
Deducing the permutations and their kernel at each real place gives the
matrix input to the Harris signature product and its Weyl coset calculation.
