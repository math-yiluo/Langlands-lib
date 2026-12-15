# Spectral tests at compatible levels

`TraceSpectrum.ofFactors` constructs a spectral test from a twist, a family of functions with archimedean regularity, and finite Schwartz–Bruhat functions agreeing with the family on the exceptional set. It takes the bound of one on the dimensions of fixed spaces away from this set as an argument.

## Origin and proof

Continuity of the infinite product follows from the continuity of the projections and the individual tests. Compact support follows in independent coordinates by `hasCompactSupport_chartProduct`. For integrability on the full group, `isAdelicTestFunction_of_factorization` applies using the levels and integrality conditions of the spectrum. `restrictedTest_eq_spectral` identifies its restricted product with the required function.

`TraceChartMaps.division_dim` uses compatibility of the levels to identify the CM levels with integral matrix levels via `IsTraceChart.splitLevel_eq`, then applies `split_finrank_fixedVectors_le_one`. For `unitary_dim`, expressing the good rational place as a prime place and identifying the level with that of the good chart allows `unitary_finrank_fixedVectors_le_one` to apply by unramifiedness. Both bounds hold for every summand of the respective spectrum.
