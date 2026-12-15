# Weyl actions on a relative spectral line

`lineAction` indexes the identity and negation on $\mathbb R^{\{0\}}$ by
`false` and `true`. Both preserve Lebesgue measure.

Suppose a presented parabolic has a Levi projection and a linear coordinate
chart $e_r$ from this line onto its relative parameter space. The theorem
`selfWeyl_sign` says that a rational self-Weyl conjugation acts on the
relative space by one of these two maps in the given chart. Indeed,
`exists_relativeWeylParameter_linearEquiv` gives invariance of the relative
space, and `exists_pow_realWeylParameter_eq_one` gives finite order. The
image of $e_r(1)$ is a real multiple of that vector. A positive power of
the multiplier equals one, so it is $1$ or $-1$.

For a connected reductive ambient group, `weylParameter_eq_of_line_eq`
shows that the action on the relative line determines the entire complex
parameter map. The splitting `relativeAmbientParameterEquiv` writes a real
parameter as a relative term plus an ambient pullback. Weyl conjugations fix
the latter. Equality on real parameters implies equality on complex
parameters by `weylParameter_eq_of_realWeylParameter_eq`.

Thus, given **one** self-Weyl conjugation with parameter map different from
that of the identity, `lineWeylEnumeration` indexes the complete Weyl set
without repetition by the two booleans. It uses the given representative
for reflection and the identity representative for the positive sign.
The nonidentity assumption concerns the induced map on parameters, so a
nonidentity group element alone does not suffice.

`exists_selfImaginaryOperators` supplies the family of imaginary
intertwining operators for any collection of such conjugations, including
the two representatives above. It uses the same Levi, Iwasawa compact,
compatible Haar measure, full chart and normalized compactly supported
weight at source and target. The remaining geometric and analytic data
are the hypotheses of `imaginaryIntertwiningExistence`. The full-coordinate
measure condition follows from `measurePreserving_realWeylParameter`, and
choice assembles the individual operators. The operator construction does
not require relative dimension one.
