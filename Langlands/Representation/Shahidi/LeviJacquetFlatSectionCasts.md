# Section transport for adjacent Jacquet integrals

The raw flat source is obtained by undoing the zero-twist product
equivalence on the ordered nested source and applying induction in
stages. Its ordered flattening differs only by transport across the
identification of the flattened shape and inducing family. Eliminating
these data equalities proves heterogeneous equality of the sections.

For the target, `blockDiagonalTargetCast` is inverted before the rank
cast and the ordered cast are applied. The inverse cast preserves the
section by `inducedCast_heq` and inverse cancellation. The rank cast
preserves the section by eliminating the equalities of rank, shape,
refinement, family and parameters. Composing the three heterogeneous
equalities identifies the raw target section with its ordered form.

These are transport identities for the flattened section maps in
`LeviJacquetStagesFlatIntegral`.
