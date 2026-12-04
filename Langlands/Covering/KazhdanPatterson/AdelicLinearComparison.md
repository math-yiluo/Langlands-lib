# Local matrix families and matrix units over a restricted product

`adelicLinearRestrictedEquiv` identifies the restricted product of
local general linear groups with the matrix-unit group over the
restricted product of the local rings. At almost every place the group
level consists of matrices whose entries and inverse entries belong
to the corresponding subring. The levels at the remaining places
may be arbitrary subgroups.

Evaluation at each place gives the local matrices. There are finitely
many entries to test, so evaluation sends every matrix unit to a
restricted family. Assembly takes the local entries and local inverse
entries to the entries of two matrices over the restricted-product
ring. Their products are the identity because this is true after
evaluation at every place. The two maps are inverse and preserve
multiplication by the same evaluation test.

`adelicLinearRestrictedEquiv_diagonal` identifies the rational
restricted-product diagonal with the entrywise rational map to matrix
units over the restricted-product ring. The argument generalizes the
matrix assembly of `Langlands.Global.FiniteAdelicGL.RestrictedProduct`
to the levels used in the Kazhdan–Patterson construction. See
*Metaplectic forms*, §0.2, pp. 49–51 (PDF pp. 16–18), for the use of
the restricted-product group and its rational diagonal.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
