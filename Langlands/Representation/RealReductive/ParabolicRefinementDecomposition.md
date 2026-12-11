# Orthogonal decomposition after parabolic refinement

The equivalence `ParabolicPair.refinementParameterEquiv` identifies the
exponent of the refining parabolic with a pair of inner and outer
exponents. Its inverse restricts the exponent to the two split directions.
In particular, each restriction of an imaginary exponent is imaginary.

The theorem `refinementInduction_isOrthogonalSumOf_of_commutant_bound`
starts with a finite orthogonal sum of irreducibles for the inner normalized
induction. Inducing the inclusions at the fixed outer exponent gives an
orthogonal decomposition of the iterated induction. The inverse of
`refinementEquivalence` transports these inclusions to the direct induction.
Each summand is nonzero by nonvanishing of normalized induction. For
unitary direct induction, the dimension bound on its commutant then proves
irreducibility of all the transported summands.

This is the induction and commutant argument used in Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for
real groups* (1983), §3.7, pp. 3.20–3.21. The inner decomposition and
the commutant dimension bound enter as hypotheses.
