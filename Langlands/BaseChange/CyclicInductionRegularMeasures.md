# Common centralizer measures for regular cyclic induction

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)* (1995), §§3.5–3.6, printed pp. 140–141, normalize Haar measure on
the common regular centralizer and use it in both quotient measures.
Remark 3.6.1 observes that the matching equation is independent of the
choice of common measure.

The [restriction isomorphism](CyclicInductionRestriction.md) takes the
largest compact open subgroup of the extension centralizer onto the
largest compact open subgroup of the base centralizer. The normalized
Haar measure therefore has the same pushforward to the base group from
either side. The same argument for conjugation in the base group
identifies the pushforwards for two restricted elements related by that
conjugation. This is the measure relation in the converse covariance
hypothesis of `IsKappaTransferCompatible`.

`KappaMatchAt.of_compatible` passes from one compatible quotient pair
with common centralizer Haar measure to arbitrary such pairs. Haar
uniqueness gives a positive ratio for the two choices on the extension
centralizer. Equality of pushforwards and the measurable embedding of
the base centralizer imply the same ratio there. The Weil formula
scales both compatible quotient measures by the inverse of that ratio.
Both orbital integrals scale with the quotient measure, so canceling
the common scalar proves the required matching equation.
