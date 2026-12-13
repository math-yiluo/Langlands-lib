# The matrix factors in the spherical integral

`MatrixChart.hasSphericalIntegral_elementary` evaluates the ambient spherical
integral at an elementary reflection using the factor `R.rankOneC` of a matrix
root datum. Its parameter $z$ has absolute value less than one and satisfies `HasCorootParameter` by agreeing with
the given ambient character on all torus elements satisfying `HasCorootOrders`
for the entry. The matrix chart may also describe a Levi, provided the entry is
positive in that chart. The integral in this theorem is taken in the full group.

The proof uses `kind_eq_entryKind`. Split and inert pairs away from the center
are reduced with residue cardinality that of the coefficient field. A long
entry at an even center cannot have a half-entry because reversal has no fixed
index. At an odd center the midpoint is fixed and its block agrees with the
endpoints by monotonicity of the block index. The weight identity from
`entryWeightHom_long_eq_two_mul` then gives the half-entry. In both middle cases
the degree is halved, since the coefficient field has residue cardinality the
square of that of the fixed field. In the multipliable case this also reduces
the square root in the numerator of `R.rankOneC` to the fixed field cardinality.

For each reflection the corresponding `hasCorootOrders` lemma identifies $z$
with the character value at the explicit coroot applied to a uniformizer.
The four integral evaluations now follow from `PrincipalSeriesSplitStep`,
`PrincipalSeriesInertStep`, `PrincipalSeriesMiddleStep` and
`PrincipalSeriesOddMiddleStep`.

In the full matrix chart `hasCorootParameter_full` verifies the parameter
hypothesis for `R.z` by `MatrixChart.z_eq_of_hasCorootOrders`.
