# Canonical cuspidal classes from norm-one restrictions

`AdelicNormOneCanonicalCuspidalClassStatement` concerns a connected reductive
group scheme over a number field with affine underlying scheme and
locally finite-type structure morphism. Suppose a continuous complex-valued
adelic function \(f\) is left rational-invariant and has zero proper
parabolic constant terms in the sense of
`HasZeroProperParabolicConstantTerms`. If the restriction to the norm-one
rational quotient is square-integrable for `normOneRationalQuotientHaarMeasure`,
then it is almost everywhere the pullback of a class in
`canonicalFullAEL2CuspidalSubmodule` along
`canonicalNormOneQuotientHomeomorph`.

The proof transports the norm-one restriction to the positive rational
quotient by its measure-preserving equivalence. There the square-integrable
function defines an \(L^2\) class. The theorem
`mem_fullAEL2CuspidalSubmodule_of_normOneRestriction` shows that this class
is cuspidal from the constant-term hypothesis on \(f\).
The equivalence `canonicalL2Equiv` transports the class to the canonical
quotient and preserves this cuspidal condition by
`mem_canonicalFullAEL2CuspidalSubmodule_iff`. To identify its representative,
the proof checks the quotient maps on coset representatives and pulls back the
almost-everywhere equality along the measure-preserving equivalence.

This is a consequence of the norm-one restriction and canonical quotient
comparisons in `GroupSchemeRestrictionCanonicalCuspidalL2`,
`AdelicNormOneClassicalCuspidalDensity`, and `AdelicPrincipalQuotientProduct`.
