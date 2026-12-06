# The column section and compatible upper unitriangular lifts

The matrix `borelMatrixUpperUnipotent X` has the strictly upper entries
of `X`. The block used in `borelColumnLift` has entries only in its
specified column above the diagonal. Their decreasing column product
has the strictly upper entries of `X`. In a cross term in the matrix
product the intermediate column of the left factor would have to be
smaller than the column of the right factor, whereas the left factor's
column is strictly greater. Thus each strict entry comes from just its
own column factor.

A compatible lift is a homomorphism on the adelic upper unitriangular
group whose restriction to each rectangular block is the given block
lift. The canonical splitting satisfies this condition. Applying a
compatible homomorphism to the column product identifies the column
section with that homomorphism on the actual matrix. It also shows that
invariance under the block lifts implies invariance under the full lift.
For the intertwining integrand, the supported Weyl minus matrix is
obtained by reindexing along `weylMinusEntryEquiv`.
