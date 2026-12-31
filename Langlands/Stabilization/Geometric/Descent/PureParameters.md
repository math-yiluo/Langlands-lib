# Algebraic changes of charts with integral level comparison

`Adjusted` packages an element of the global simply connected group over
the algebraic closure, equality of the resulting restricted cocycle with
the desired local cocycle, and a component localization comparing the
changed chart with the local chart. This packages the data needed at one
index for `PureFamily.localization`. When the two cocycles already match,
`Adjusted.of_matches` uses the unit change and `Adjusted.compares_original`
removes its conjugation from the comparison.

The existence results for general changes assume
`LocalAlgebraicPointDensityStatement`. Given two global representatives
related at a place, their transport scheme has a point over the completion
by `Transport.point_of_related`. Apply density on the whole point space to
choose such a point with a geometric lift. Its coordinate changes the first
representative so that its restriction equals that of the second. Hence,
when the second matches the local chart, `exists_adjusted` can apply
`exists_comparison` to the changed first chart.

For `finite_adjusted` the same two global charts are used at every finite
place. `Transport.finite_lifts` applies the density hypothesis to arbitrary
nonempty open sets and uses `exists_parameters_of_smooth_connected` on the
smooth geometrically connected affine transport scheme. This chooses lifted
parameters outside a finite set, integral almost everywhere for each fixed
regular function. Fill the exceptional set by individual lifted points.
The two regular maps of `PureTransportMaps` specialize at these parameters
to maps compatible with the component localizations in both directions by
`map_coefficient` and `symm_map_coefficient`. The result now follows from
`ComponentLocalization.eventually_level_eq_of_family`. The finite exceptional
set for the equality may depend on the pair of global charts.
