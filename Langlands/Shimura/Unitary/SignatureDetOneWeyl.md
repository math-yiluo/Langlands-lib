# The real Weyl group of the determinant-one signature group

For \(n>0\), a determinant-one signature unitary matrix normalizes the
determinant-one diagonal torus if and only if it normalizes the full diagonal
torus. The scalar-times-determinant-one decomposition expresses each full
diagonal point as a scalar times a determinant-one diagonal point.
Conjugation fixes the scalar, so both normalization tests amount to the
same condition. This is `signatureDetOne_mem_normalizer_iff`.

The coordinate-line permutation of a full normalizer element has a
determinant-one representative. Factoring off a scalar leaves an element of
the normalizer and keeps the permutation, since the scalar lies in the
diagonal torus. Restricting the permutation homomorphism to the
determinant-one normalizer therefore preserves its image. Its kernel is the
intersection of the original kernel with the determinant-one group.
`signatureDetOneDiagonalWeylEquiv` identifies the quotient by this kernel
with the same block-preserving permutation group calculated in
`SignatureTorusWeyl`.
