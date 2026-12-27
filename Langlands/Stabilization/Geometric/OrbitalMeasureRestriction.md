# Detecting a class on a restricted orbit

This is a measure argument for orbital products in J. Arthur,
*A stable trace formula I. General expansions*, §2, pp. 30–31,
using the ratio in §1, (1.4). An integral over the full orbit can
be tested against clopen cuts in a quotient at the added places.
The class one wants to detect there need only be Borel.

`OrbitalEvaluation.meet` compares two evaluations over a common
second countable zero-dimensional Borel space. Fix one test for
each evaluation and a scalar. Suppose the values on their
corresponding clopen cuts are proportional with that scalar and
the scaled second value is nonzero. The weighted vector measures
are proportional on the clopen sets by `weighted_cut`. These sets
form a generating family closed under intersection and include
the whole space, hence the measures are proportional on all
Borel sets. On the measurable set carrying the second evaluation
the scaled measure has its nonzero total value. `exists_point`
then finds a point in the first parametrization lying over that
set where the first test is nonzero.

`DistributionBasis.OrbitalRatio.evaluation` supplies the first
type of evaluation for an orbital basis vector, by restricting
points in the height domain and projecting through a central
extension. It uses the centralizer quotient with the given
measure and the reciprocal orbital ratio. The orbit map is
measurable by the conjugacy measure statement and the restriction
and projection are continuous on the component. Integrability
and the value formula come from `OrbitalRatio`. The separate
lemma `evaluation_mem` keeps the full point in the given orbit
by exhibiting the conjugator on quotient representatives.
