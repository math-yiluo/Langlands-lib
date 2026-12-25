# Trace and transfer of the localized average

`fullLocalization` proves `FullLocalizationStatement`. Given a supported
test $f$, the realization clause of `FullSourceAt` supplies a source
test $t$ whose evaluation is the average
$\tfrac12(f+f\circ\sigma^{-1})\circ e$ (`outerAverage`). The same $t$ is
used for the operator value and for every matching ordered pair. The
proof treats the operator and orbital sums separately.

## The operator value

* `inner_trace`: if $y\epsilon=\epsilon\sigma(y)$ for all $y$, the
  action of $\epsilon$ is a linear isomorphism from the representation
  precomposed with $\sigma$ to the original representation
  (`twistedDistribution_eq_of_equivariant`). It commutes with every
  self-intertwining map. Hence the two twisted distributions agree.
  `twistedDistributionEquiv`, applied to $\sigma$, equates the twisted
  distribution of the precomposed representation at $f$ with that of the
  original representation at $f\circ\sigma^{-1}$, for the image measure
  under $\sigma$. That image is the Haar measure again. Together these
  give equal values on $f\circ\sigma^{-1}$ and on $f$, hence also on
  their average.
* `transport`: to identify the integrated action on an inclusion, it
  tests both sides against an arbitrary linear functional. The source
  action is the integral of $t$ against the group action
  (`Hecke.integratedAction_dual` on the table side). Equivariance of the
  inclusion and change of variables along the measure preserving group
  identification $e$ then give the integrated action on the
  corresponding occurrence.
* `resolved_trace`: the inclusions, projections, diagonal blocks and the
  actions from `transport` form an `OccurrenceAction` for the single test
  $t$, with trace given by `Model.hasFiniteTrace`.
  `OccurrenceAction.trace_eq` writes the block trace as the common
  diagonal weight $w$ times the sum of the twisted distributions of the
  average. `inner_trace` removes the average in each summand.
* `operator_value`: this computation is specialized to the occurrences of
  the residual packet with $w=[G:G^\circ]^{-1}$. The resulting sum is the
  operator value `P.R.value P.p P.z f`.

## A matching ordered pair

Assume `FullTargetAt` and let $p$ be an ordered pair matching $f$.

* The product test of $p$ is restricted to the connected ordered pair and
  pulled back along the target coordinates $\delta$ (`pairRestriction`).
  The target realizes this smooth test by some $q$.
* Matching of $t$ and $q$ is checked for each regular class $\gamma$.
  `Orbits.Coordinates.raw_comp` along $e$ moves the weighted source sum to
  the reference orbits. The measure preserving property of $\sigma$
  gives that of $\sigma^{-1}$. `Orbits.raw_average` then removes the
  average, and the matching condition of `FullTargetAt`, applied to the
  original $f$, gives the stable target sum of $q$.
* For the value, the table distribution identity of `FullTargetAt` writes
  the target value of $q$ as the product form on the extension of the
  restricted test. The product test vanishes off the connected ordered
  pair (`productTest_support`), so `pairExtension_restriction` returns
  the product test itself. `productForm_test` identifies its product
  form with the ordered value `P.pair.value p`.
