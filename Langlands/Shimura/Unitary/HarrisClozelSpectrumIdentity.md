# From adelic traces to the traces of spectral tests

`TraceChartMaps.IsCanonicalPair` specifies the two operators used with convolution. The division operator is the continuous linear map of `divisionCanonicalTwistIsometry`, and the unitary operator is the identity.

## Origin and proof

The restricted products in `exists_extended_trace_multiplier` use sets of places containing all infinite places. The products in `SpectrumTest.extended` keep infinity separate. The lemmas `upper_restrictedTest` and `lower_restrictedTest` use `restrictedTest_eq_spectral` to identify these functions when the infinite product and finite factors agree and the levels agree outside the original support. On the division side `divisionTestPlaces_primeBlockSupport` identifies the enlarged finite set with the union of the original set and the CM primes over the added rational primes.

Given these function identities, the canonical pair condition, integrable adelic test functions, and an equality of their traces with multiplier `b`, `hasTrace_of_comparison` gives `SpectrumTest.HasTrace` on both sides with values `b * z` and `z`. It chooses the ordinary trace as `z`. The trace class assertions follow from `divisionCanonicalTwistedTraceExpansion` and `rationalUnitaryCanonicalTraceExpansion`.
