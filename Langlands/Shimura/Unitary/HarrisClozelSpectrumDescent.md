# Unramified base change from a spectral comparison

`TraceCharts` restricts the charts at a prime to those giving the same orders as the good chart. `TraceChartMaps` records goodness outside a finite set and matched corner maps for all these charts. `nonempty_traceChartMaps` constructs such a family under the spherical fundamental lemma and base change existence hypotheses, given compatible division levels and agreement of both systems of spectral levels with the indicated subgroups away from the finite set.

`TraceChartMaps.Comparison` asks for the trace comparison for every family of trace charts. Assuming it, `TraceChartMaps.exists_baseChange` takes a division summand of nonzero coefficient isolated by its good Hecke characters, with prescribed split local transfers away from the exceptional set. It gives one unitary summand of nonzero coefficient whose local factors satisfy `IsUnramifiedBaseChange` for every trace chart at all but finitely many of the remaining primes.

## Origin

The construction uses `IsTraceChart.splitLevel_eq` and `IsTraceChart.unitary` to identify the levels. The volume conditions in `nonempty_primeCornerMaps` follow from the two spectra. For the spectral implication, `divisionGoodChart` supplies the initial choices for `SpectrumTest.exists_eigenvalue_match`. Inversion and separation follow from the fields of `PrimeCornerMaps`. On the selected terms the fixed spaces are nonzero lines, so `SummandFactorization.cornerAction_local` identifies their scalar actions. The `baseChange` field now applies to the matching eigenvalues and the given split transfers.
