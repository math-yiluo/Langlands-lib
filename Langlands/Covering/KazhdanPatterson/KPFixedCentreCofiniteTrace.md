# The trace on almost-everywhere lifts

`KPTraceCoverData.HasCofiniteTrace` records summable sector weights for a
fixed product and the value of their sum over the summands lifting a given
cuspidal source at almost all finite places. The exceptional set may depend
on the summand. `HasCofiniteTrace.exists_lift` gives a nonzero contributor
satisfying that lifting condition whenever the specified sum is nonzero.

## From a common exceptional set to individual ones

`cofiniteTrace_of_eventually_isolated` uses `HasIsolatedTrace` for every
sufficiently large finite set $V$ with the same weights and the same total.
For each index, the indicator of lifting outside $V$ tends to the indicator
of lifting at almost all places. Indeed, a finite exceptional set eventually
lies inside $V$, and a summand failing at infinitely many places is always
excluded. The norms of the original weights give a summable bound. Dominated
convergence for series now identifies the limit of the constant totals.

## Matched test products

The same choice of pointwise or orbital matching at infinity works for every enlargement of the finite exceptional set.

`HasEllipticMatchingFactors.cofiniteTrace` applies this argument to the
comparison in `KPFixedCentreIsolatedTrace`. It assumes the matching,
transfer, measure, operator and sector hypotheses there, compatible central
characters, unit pairs outside some finite set, and tame targets for every
sufficiently large exceptional set. Enlarge the exceptional set to contain
both the distinguished places and the exceptions to the unit condition.
Each such isolation has precisely the same weights and ordinary compression
trace. Thus this trace equals the sum over all almost-everywhere lifts in
the sector. No trace nonvanishing or ellipticity of those lifts is asserted.
