# Exceptional residues on compact-finite sections

`kpExceptionalResidueKFinite` proves [the compact-finite residue theorem](KPExceptionalResidueKFiniteStatement.md)
by applying [the reduction to three analytic results](KPExceptionalResidueKFiniteFromInputs.md).
The continuation and the residue are tested on the same smooth, finite-level sections
that are finite under the archimedean compact subgroup.

At an exceptional point, `kpExceptionalConstantTermHolomorphyKFinite` gives a holomorphic
extension of the normalized Borel constant term near zero. Applying
`kpEisensteinConstantTermPrincipleKFinite` with denominator one gives an extension of
the normalized Eisenstein series taking values in smooth metaplectic forms. Continuity
gives the limit, and uniqueness identifies every residue on the indicated sections
with the value of this extension at zero.

Finally, `kpEisensteinLimitEquivarianceKFinite` compares the values at zero for a
section and its right translate. The reduction uses flat families through these two
sections. Both must belong to the indicated domain, so no assertion about residue
values outside that domain is needed.
