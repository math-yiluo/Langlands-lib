# Congruence indices for smooth integral models

For a smooth integral model over a Henselian local domain, reduction onto the
special fibre is surjective and its kernel is the first congruence subgroup.
`relIndex_congruenceSubgroupAt_one` uses `reduction_surjective` and injectivity
of the integral-point map to identify the index with the cardinality of the
special fibre's group of residue-field points.

When the maximal ideal is nonzero and principal, the coefficient ideal for a
successive positive pair of levels is linearly equivalent to the residue field.
`congruenceTransitionIdealSuccEquiv` composes
`Ideal.quotEquivPowQuotPowSucc` with `congruenceIdealQuotientEquiv`. For an affine
generic group, the congruence–Lie isomorphism identifies the successive group
quotient with the tensor of this coefficient ideal and the model Lie module.
A basis of rank \(d\) identifies the tensor with \(d\) copies of the residue
field, so the quotient has order \(q^d\) for a residue field of order \(q\).
Multiplying the relative indices gives \(q^{dn}\) times the order of the
special fibre's group of residue-field points at level \(n+1\). The formulas
use `Nat.card` and relative index, with value zero for an infinite cardinality.
