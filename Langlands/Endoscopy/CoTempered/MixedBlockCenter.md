# Every segment of a tempered Artin label has center zero

`rowLabel_center` gives the centering property of the ordinary GL labels for
the mixed construction of AGIKMS, Corollary 4.5.3 and §7.6. It applies to any
positive-rank tempered A-parameter and any supercuspidal correspondence.

`segmentScalar` is the central character formula from `AssemblyDeterminant`
with the scalar character of the base cuspidal datum. For a segment of length
$m$ its norm at a uniformizer is the $m$-th power of the scalar uniformizer norm
of the base twisted by $(m-1)/2$. Taking positive roots gives `center_of_scalar`.
The determinant condition on the supercuspidal correspondence identifies the
base scalar character on reciprocity images. Multiplication by the powers of
the norm in the special block gives exactly the segment character. Surjectivity
of reciprocity proves `center_of_block` when the determinant has norm one.

`ArtinBlock.center` passes from the determinant of the Artin representation to
that of the geometric special block by evaluation at the inverse Weil element,
invariance of determinant under transpose, and `localWDClass_determinant`.
For a tempered A-parameter the Arthur factor acts trivially. The Weil image
of its associated Artin representation thus has compact closure. Apply
`BlockDecomposition.det_norm` to each block, identify the block label by
`ArtinBlock.label`, and use additivity to conclude for every segment of the row.
