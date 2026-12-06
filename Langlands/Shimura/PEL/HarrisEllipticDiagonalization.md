# Diagonal representatives of Harris elliptic similitudes

The theorem `harrisEllipticDiagonalization` gives a diagonal representative
of a semisimple elliptic point in its ordinary real conjugacy class. At each
real place every diagonal entry has squared norm equal to the original real
multiplier.

The placewise standard eigenframe preserves the signature matrix, by
`signatureEllipticStandardFrame`. For the tuple of diagonal eigenvalue matrices,
the adjoint in each signature form conjugates the diagonal entries. The
elliptic norm condition therefore gives the similitude equation with the
same multiplier at all places. The inverse real matrix chart lifts this
tuple to a point, as expressed by `exists_harris_diagonal_point`. The
signature-unitary frames together give a real conjugator of multiplier one.

The module also proves `isStablyConjugate_of_placewise_isConj`, the converse
to the placewise invariance of the multiplier and matrix conjugacy classes.
The actual complex group splitting sends the real point to its real
matrix tuple together with its multiplier viewed as a complex unit. The
matrix comparison is checked on pure tensors and extended by additivity.
With a common multiplier, the tuple of complex matrix conjugators and the
unit scalar conjugate the two images. Applying the inverse group splitting
gives a conjugator in the complex point group.
