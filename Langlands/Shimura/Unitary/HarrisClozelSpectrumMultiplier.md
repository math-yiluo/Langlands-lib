# Spectral comparison from matched adelic tests

`TraceChartMaps.HasSignatureTests` says that the infinite factors of two spectral tests are the products obtained from the specified `HarrisClozelArchimedeanTests` in the signature charts.

`TraceChartMaps.comparison_of_matching` proves `TraceChartMaps.Comparison` under the following hypotheses.

* The signature and quasi-split conditions of `exists_extended_trace_multiplier` hold. The original set of primes covers the finite bad places. The division levels satisfy the uniform integrality and eventual membership conditions, are compatible with the rational division levels, and agree with the spectral levels off the original support. The unitary levels there agree with the good levels.
* The original tests satisfy `ExceptionalMatching` with the given split exceptional tests at a prime of the original set. The finite unitary tests on that set are the corresponding products. The unitary local Haar measures are right invariant.
* The spectral tests satisfy `IsCanonicalPair` and `HasSignatureTests`.

## Origin and proof

This gives the trace hypothesis in `TraceChartMaps.exists_baseChange` from the geometric comparison. Fix charts and a finite set of additional primes. The open compact spectral levels give the required openness and compactness of the division levels off the original support. Apply `exists_extended_trace_multiplier` on the union of the two sets, using `levelPointHaar` on the rational division group at the added primes. This fixes a nonzero multiplier before choosing a tuple of spherical tests.

For each tuple, `exceptionalMatching_upperTests` preserves the old matching and split pair, and `matchingExtension` gives matching at the new primes. The signature tests at infinity are independent of the finite extension. Apply the multiplier identity and identify its restricted products by `upper_restrictedTest` and `lower_restrictedTest`. Finally `hasTrace_of_comparison` supplies the two trace values with the chosen multiplier.
