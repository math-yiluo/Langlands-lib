# Orbital measures and separation of regular representatives

AGIKMS (arXiv:2410.13504v3), Appendix D.3, pp. 183–184, uses nilpotent
orbital integrals in local character expansions and singles out regular
orbits for Whittaker coefficients. `QuotientOrbitsStatement` derives the
measure and support properties used in that argument from hypotheses
on the orbits and their integrals.

For a point \(x\) and its stabilizer \(S\), `QuotientOrbital` requires
a Borel measure on \(S\backslash G\) compatible with the given group
measure and a right-invariant Haar measure on \(S\). All ambient
Schwartz–Bruhat tests pulled back by \(Sg\mapsto g^{-1}x\) must be
integrable. Their integrals give the specified distribution. `OrbitSupport`
means the distribution is invariant under the group action and has
support exactly \(\overline{Gx}\).

Consider a germ model over a nonarchimedean local field of characteristic
zero with continuous action. Assume the regular and lower terms satisfy
`QuotientOrbital` at their respective representatives. A closed set \(N\)
contains all the orbits, and removing any one regular orbit from \(N\)
leaves a closed set. Regular indices label distinct orbits, all disjoint
from the lower orbits.

Then the regular family satisfies `GermModel.Orbital`, each regular
term satisfies `InvariantOrbital`, and all terms satisfy `OrbitSupport`.
Each regular representative lies outside the supports of all other
terms. This gives the support conditions of `GermModel.AtOrbit` without
addressing its lattice and multiplicity hypotheses.
