# Preserving the exceptional matching conditions

`TraceChartMaps.ExceptionalMatching` combines `IsMatchingFiniteFamily` on a finite set of rational primes with `IsSplitChartPair` at a specified split factor. The factor's rational prime is required to belong to the set in `exceptionalMatching_upperTests`.

## Origin and proof

These are the two conditions on the original finite tests in `exists_extended_trace_multiplier`. The lemma `upperTests_above` applies `upperTests_old` after descending a CM prime through the real subfield to its rational prime. Consequently every factor of `finiteDivisionProduct` over the original set is unchanged by the spherical extension. The two components of the split pair are also unchanged, since the conjugate CM prime lies above the same place of the real subfield. The extended functions are Schwartz–Bruhat, so they have the required local constancy and compact support.
