# Coefficient-field degrees over the base residue field

A continuous field embedding induces a residue field embedding. The finite
field cardinality formula gives a power of the base residue cardinality at
each component. The two directions of conjugation give opposite inequalities
for the cardinalities in a paired orbit, so the degrees are equal.

At a fixed component the scalar map factors through the fixed subfield.
Use `fixedFieldLocalData` to give this field the restricted discrete valuation.
As in the ramification calculation of `UnramifiedQuadraticNorm`, a uniformizer
of the fixed field still has order one in the coefficient field. The local
degree formula of `LocalFieldIntegerExtension` therefore gives residue degree
two. The resulting square of the fixed field cardinality gives even degree
relative to the base field.

`baseEntryDegrees` and `upperEntryDegrees` supply the arithmetic inputs to
`exists_full_matrixRootData` and `exists_levi_matrixRootData` in
`PrincipalSeriesMatrixRoots`. Both use the original base field cardinality,
as required in `UnramifiedSimilitudeSphericalCFunction`.
