# Spectral comparison with regular support at a split place

`TraceChartMaps.RegularMatching` combines `IsMatchingFiniteFamily` on the selected set $t$ with `HasSplitRegularSupport` at one split place, using a central simple completion chart. The place need not be a division place.

`TraceChartMaps.comparison_of_regularMatching` assumes regular matching for the finite division tests and a family of finite unitary factors, whose products on $t$ give the rational unitary tests. The selected prime under the split place lies in $t$. The other assumptions are those of `comparison_of_matching` concerning rank or a second real embedding, quasi-splitness at nonsplit finite places, coverage of bad places, Haar measures, compatible levels, canonical operators and signature tests. The conclusion is `M.Comparison X Y`. For each chart family and finite enlargement, a common nonzero scalar relates the two sums of spectral terms for every tuple of tests there. No nonvanishing of an individual spectral term follows here.

## Origin and proof

The argument adapts `HarrisClozelSpectrumMultiplier` to support conditions independent of a particular local representation. `regularMatching_upperTests` uses `upperTests_above` on the original primes to preserve the division products in the matching relation and both CM factors in the support condition. Local constancy and compact support hold for each new test. For a finite enlargement, `exists_regular_trace_multiplier` gives the scalar before the tuple of tests is chosen. Apply it using `matchingExtension`, identify the restricted tests by `upper_restrictedTest` and `lower_restrictedTest`, and use `hasTrace_of_comparison` to express the identity through the spectral terms.
