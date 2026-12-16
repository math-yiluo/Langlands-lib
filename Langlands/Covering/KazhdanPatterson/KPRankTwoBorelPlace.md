# A local Borel point in the adelic group

`borelIdeles` inserts each diagonal entry of an upper triangular GL₂
matrix at a finite place, giving idèles whose other components are one.
`borelPlace_factor` factors the image of the matrix under
`kpLinearPlaceMap` as a point of the adelic unipotent image times the
standard Levi point of this pair of idèles.

In the matrix realization, evaluation at the given place recovers
the local matrix and evaluation at all other places gives the identity.
This identifies the two diagonal entries with the chosen idèles and
shows that the entry below the diagonal vanishes. Right multiplication
by the inverse diagonal matrix rescales the columns and leaves a matrix
which is upper triangular with diagonal entries one. The unipotent
subgroup of the singleton block shape is the upper unitriangular group,
so the standard parabolic family identifies this quotient with an element
of the desired adelic unipotent image.
