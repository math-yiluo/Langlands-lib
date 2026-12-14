# The longest permutation of a standard Levi

`StandardLeviShape.blockReversal P w` reverses each block in factor `w`.
The optional shape `none` gives the reversal of all coordinates.
This is the permutation needed for the open cell in the matrix description of
principal series. Its construction follows from the coordinate labels of
`SimilitudeLevelLevi`.

For a coordinate $i$ take the least and greatest coordinates $a,b$ with the
same block label. The reflection $a+b-i$ lies between them, hence has that
label by `blockLabel_mono`. The endpoints depend only on the label. Thus
reflection is involutive and reverses every strictly ordered pair in one
block. `blockReversal_positiveEntry` applies this to the positive entries.

By `blockLabel_bar_eq_iff`, the corresponding block in the conjugate factor
has endpoints given by reversing $b$ and $a$, in that order. Substitution
in the reflection formula proves `blockReversal_bar` and hence the mirror
condition required for unitary permutation matrices.
