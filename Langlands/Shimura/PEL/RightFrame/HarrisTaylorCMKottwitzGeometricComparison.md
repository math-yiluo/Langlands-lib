# Geometric comparison for the prescribed Harris orbital values

`HasSameNormalizedStableOrbitalIntegrals` means two real tests have equal
stable orbital integrals on each semisimple real stable class for every
system of class measures with density scale one. This is the real-test
condition shared by the stable and rank-two geometric comparisons.

`geometricValue_eq_of_normalizedStableOrbitalIntegrals` compares the
geometric sums at a common finite test and product Haar measure of the
Harris quotient. It assumes division and takes the inner-twist covolume
and finite congruence-volume order-independence propositions as hypotheses.
The proof extracts the finite Haar factor normalized at the given open
subgroup. In rank at least three or with another real place, the stable
geometric comparison uses the arithmetic volume hypotheses and the
`numberFieldUnitaryConjugateRepresentatives` theorem. In the remaining
rank-two case with one real place, the comparison uses the identification
of semisimple stable classes with ordinary classes and compares the ordinary
orbital terms.

`geometricValue_eq_of_prescribedStableValues` applies this comparison to
two tests satisfying `HasStableOrbitalValues` for the same coefficient
representation and real Haar measure. The tests give the same elliptic
formula and both give zero at nonelliptic classes. This supplies the
real-test replacement in the geometric expansion of Kottwitz (1992),
around (4.1) and Lemma 4.1, pp. 660–661.
