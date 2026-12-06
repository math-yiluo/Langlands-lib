# Entry pattern subgroups of upper unitriangular matrices

Let `R` be a commutative ring and let `P` be a transitive relation on the
matrix indices. The subgroup `unitriangularPattern P` consists of upper
unitriangular matrices whose strictly upper entries vanish outside `P`.
The product law uses a cross term through an intermediate index only when
both shorter entries are allowed. The inversion proof uses the same law
for the product of a matrix with its inverse, by induction on the entry gap.

For a decidable pattern, `unitriangularPatternEquiv` reads the allowed entries
and inverts this operation by extending an array by zero outside the pattern.
Over a commutative topological ring it gives the homeomorphism
`unitriangularPatternHomeomorph` for the inherited subgroup topology and the
array product topology. This specializes the strict entry coordinates of
`UnitriangularEntryCoordinates` to support conditions used for Bruhat cells
and column subgroups.

On a second-countable commutative topological ring with its Borel
σ-algebra, product measure from a σ-finite additive translation-invariant
scalar measure is preserved by both left and right multiplication in
pattern coordinates. Each translation adds a correction that depends only
on coordinates of strictly smaller gap. The proof uses
`finiteTriangularTranslation` for the resulting change of variables.
