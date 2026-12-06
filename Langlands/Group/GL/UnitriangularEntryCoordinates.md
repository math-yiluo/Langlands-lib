# Upper unitriangular entry coordinates over a ring

For a commutative ring `R`, `unitriangularEntryEquiv` is the equivalence
between upper unitriangular `r × r` matrices and their strictly upper
entry arrays. Its inverse forms the strict upper matrix from the array and
uses `upperUnipotentOfStrict` to add the identity. The multiplication
formula is the scalar-entry instance of `BlockShape.radicalCoordinates_mul`
for the singleton block shape. Each cross term uses two strictly smaller
positive entry gaps.

For a commutative topological ring the equivalence is a homeomorphism for
the subgroup topology of `GL_r(R)` and the finite product topology on the
arrays. Reading an entry is continuous. The inverse follows from continuity
of the matrix constructor `upperUnipotentOfStrict`. This extends the entry
chart `upperEntryCoordinates`, which is formulated over a field, to the
commutative rings used for the adelic matrix group.
