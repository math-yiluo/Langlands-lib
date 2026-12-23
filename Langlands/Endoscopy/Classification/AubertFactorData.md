# Principal tests from the normalized factors

`PrincipalCuts.Rational.MatchingData.ofFactors` constructs a matching datum
from the transfer factors and compatibility of the measures, with trivial
source character and the ordinary realization of the stable target. These
hypotheses concern the groups and their chosen normalizations.

The remaining analytic and finiteness requirements follow from the
simultaneous transfer results. `semisimpleOrbitProper` and `weightedIntegrable`
give source convergence. `stableConvergence` uses the same properness result
and `orbitIntegrable` for the target. The geometric uniqueness theorem
`normClass` lets `matchingFinite` produce a finite transversal on each source
locus, including empty loci.

The choice of those transversals has no effect on the tests. In `row_eq`,
apply `matchingCovariance` with the same target point on both sides and
central translation by the identity. The character multiplier is one.
Rewriting the row evaluations gives `matches_iff` for any family of source
transversals.
