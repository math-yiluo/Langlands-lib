# Changing the presentation of the central quotient

The ordinary coefficient sum in Arthur, *A stable trace formula I.
General expansions*, §2, pp. 29–30, (2.6), uses rational pairs modulo
conjugacy and translation by central units. Its support condition uses
the factorization in (2.4) of the same section. Arthur invokes these formulas for
ordinary descent in *A stable trace formula II. Global descent formulas*,
§1, pp. 12–13, (1.4). For a fixed global central torus this
module derives a change of presentation of the projection input. It
allows the global quotient constructed by `QuotientFrame.globalExtension`
to be used in the unipotent block of a descendant.

`SameRationalClass.of_kernel_eq` retains both conjugators. The existence of
the required translating unit transports along equality of the embedded
kernels. `InvariantRow.toKernel` and `InvariantRow.ofKernel` keep the
rational representative, measure, orbital ratio and raw coefficient.
Equality of the kernels identifies the order of the unit stabilizer and
therefore the mass. `InvariantExpansion.toKernel` and its reverse keep the
finite indexing type, use the class comparison for uniqueness and coverage,
and leave the level and label conditions unchanged. The sums agree term by
term.

`RawInvariant.projection_toKernel_iff` transports existence of an expansion,
support and the projection identity for every realized expansion in both
directions. Hence `RawInvariant.throughQuotient_iff` reduces existence of
a suitable quotient presentation to the same projection input on the
constructed quotient, at every admissible elliptic label of the specified
unipotent block. The analytic projection identity itself remains an input.
