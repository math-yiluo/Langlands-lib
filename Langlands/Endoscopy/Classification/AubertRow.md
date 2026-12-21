# Principal matching rows in packet charts

Apply `OrbitChart` separately on the source and the stable target to carry
fixed rational rows to the packet groups.

This construction derives the packet comparisons of `SwapPrincipal` from
coordinate changes on the measured groups. `Row.push` maps the two finite
sets along the injections `OrbitChart.embed` of `AubertOrbit`. It extends
the factor by $1$ off the image, where its value is unused. `factor_push`
recovers it on the image. The receiving groups are second countable.

`Row.matches_push` expands the two finite sums over their original index
sets. For each summand `OrbitChart.corresponds` and
`Orbit.Corresponds.value_eq` identify its value with that on the pulled
back test. Consequently `Transfers.presents_chartRows` gives a principal
presentation whenever the given matching predicate is defined by the
original equations on the pullbacks, using the restriction to the identity
component on the classical side.

For two pairs of charts and commuting coordinate changes, `Row.change`
identifies the finite sets by their common preimages. The factor is the
same by `factor_push`, and each pair of orbital integrals corresponds by
`OrbitChart.change`. Applying this construction to the same row on both
sides gives `GLComparison.covers_chartRows`. The two Haar normalizations
also imply `OrbitChart.calibrated` for the transition by composition of
measure pushforwards. These comparisons apply to any set of rows. The
choice of the geometric equations for a particular datum is separate.
