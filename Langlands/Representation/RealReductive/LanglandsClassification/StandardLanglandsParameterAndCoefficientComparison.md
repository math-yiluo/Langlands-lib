# Parameter and inducing coefficient comparison

`StandardLanglandsParameterAndCoefficientComparisonStatement` concerns two
Langlands data in standard position relative to the same minimal pair. For an
inner-type group, a common irreducible quotient identifies their split parts,
parabolic subgroups, zero Levi subgroups, and complex parameters. The statement
also gives two inducing matrix coefficients that agree on the common zero Levi
subgroup and are nonzero at some element. The inputs are basic induction, the
scalar opposite intertwiner and its coefficient limit, and the closed-chamber
growth bound.

This comparison follows Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
IV.4.8–4.9, pp. 85–87. The proof uses the real-parameter comparison to identify
the two positive trace duals. Their common value identifies the split part and
the parabolic and zero Levi subgroups. The identity conjugation identifies the
positive roots and the half-sums on the two split parts.

On any open ray in the common split part, the two normalized limits use the
same underlying coefficient. At a Levi element where the first limit is
nonzero, equality of the real parts of the exponents and
`rayExponentialNormalization` give equality of the complex exponents. Every
split vector is a difference of two open-chamber vectors, obtained by adding a
sufficiently large multiple of the positive trace dual. Linearity therefore
extends parameter equality to the entire split part. With the normalizations
equal, uniqueness of the limit along the trace-dual ray identifies the inducing
coefficients at each Levi element.
