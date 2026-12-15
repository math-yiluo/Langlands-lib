# Finite descent from detection and comparison

`SpectrumTest.TraceClass` is the trace-class condition on the original integrated test composed with its twist. In `traceClass_of_empty`, adding no new places leaves the test unchanged because `extendCorners_old` preserves the entries on the original exceptional set. Applying the trace comparison to good charts with empty additional support thus proves this condition on both sides.

## Origin and proof of finite descent

`TraceChartMaps.exists_finiteDescent` assumes a comparison for two spectral tests. On the division side the test uses the canonical twist, the finite functions of a detecting family, and a pulled-back infinite function satisfying `DetectsInfinite`. The exceptional places include both division places and all the places required by the real-base factorization. The theorem also assumes the two-place datum, the finite transfer conditions, and supercuspidal support of the division test.

`RealBaseFactorization.exists_detected_part` locates the transferred summand with nonzero coefficient. Supercuspidal support gives isolation via `SpectrumTest.isolated_of_supercuspidalSupport`. The spectral factors satisfy split transfer by `HasFiniteTransferAtPair.split_factors`. Then `TraceChartMaps.exists_baseChange` finds a single unitary summand with nonzero coefficient and base change simultaneously for all trace charts at almost all good rational places. `TraceSpectrum.hasFiniteDescent` converts this into the assertion for each compact open level, with the same summand throughout.
