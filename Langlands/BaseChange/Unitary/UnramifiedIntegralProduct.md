# Multiplication of cleared integrals

This module extends the factorization used for spherical sections in
`PrincipalSeriesIntertwiningFactorization` to arbitrary smooth sections.
It implements the length-additive composition in Casselman, *The unramified
principal series of p-adic groups I. The spherical function* (1980), §3,
pp. 397–399, with explicit integrability and measure normalizations.

For a simple step and a product $n=sv$ with the simple root outside the
inversions of $v^{-1}$, the retraction onto $U_s$ gives the second coordinate
of $x\in U_n$. Removing that factor on the right and conjugating by $s^{-1}$
gives the coordinate in $U_v$. The two inclusions in the radical decomposition
assumption and the kernel description prove the inverse identities. Since the
retraction preserves the level and $s$ belongs to the level, the product
coordinates identify the integral subgroups. Unimodularity from the modulus
assumption and `map_prod_levelHaarOn` then identify the measures. Second
countability follows from the rational realization of the group.

For an arbitrary section $f$, the function $|f|$ defines a complex-valued
section induced from $|χ|$ with the same open subgroup of right invariance.
Sections are continuous by this invariance. Apply the shorter integral formula
to the section of norms and divide by the nonzero shorter denominator. This
expresses the integral of each fiber norm as a constant times a translated
section. Its outer integral converges by the simple formula at the absolute
character. Fubini now gives the value for $f$ with the two denominators
multiplied. This argument assumes the shorter polynomial family and the
hypotheses of `SimpleStep`.
