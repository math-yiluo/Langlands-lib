# Recovering matrix orders from the unitary level

`SameChartOrders` means that two unramified charts induce the same order in every completed algebra above the rational prime. For a fixed unitary datum, `eventually_sameChartOrders` proves that at all but finitely many rational primes this holds for every pair of charts with the same unitary level. The order and level of the rational division group then coincide. In positive matrix size the open subgroups of the split local groups also coincide.

## Origin and proof

This is a consequence of the involution formula for `UnramifiedChart` in `KottwitzChart` and the criterion `eventually_integral_of_isometries` in `HarrisClozelIsometryIntegrality`.

Embed a rational antidiagonal isometry in every component of the matrix product. Each conjugation fixes rational entries, so the transported involution gives the inverse. The construction `mkPoint` in `KottwitzPrincipalSeries` with multiplier one, followed by `unitaryLocalLift`, realizes the family as a unitary point. If the isometry and its inverse are integral, the point lies in the first level. Inclusion in the second level implies integrality of its coordinates in the second chart. Thus each transition passes the rational isometry test. Applying the criterion in both directions gives equality of the orders. The level comparisons follow by testing a unit and its inverse in these orders.
