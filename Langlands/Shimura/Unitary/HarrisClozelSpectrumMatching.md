# Matching the extensions of the spectral tests

`TraceChartMaps.upperTests` and `lowerTests` extend the finite tests of the two spectra using a family of trace charts and a tuple of spherical inputs at each good rational prime. The old tests are preserved on the exceptional sets. Elsewhere the new tests are the images under the upper and lower corner maps, respectively.

`TraceChartMaps.matchingExtension` gives `IsMatchingExtension` for every finite support, assuming right invariance of the unitary local measures and the prescribed unitary products on the original exceptional set. The division measures on the rational group are `levelPointHaar` for the good levels.

## Origin

The evaluation rules follow from `TraceSpectrum.extendCorners_old`, `extendCorners_new` and `blockCorners_apply`. The tests are Schwartz–Bruhat functions. The matching proof transports adelic unimodularity across `divisionRationalAdelicEquiv` to apply `levelPointHaar_rightInvariant`. The equality `IsTraceChart.division` identifies the level with the one of volume one by `levelPointHaar_volume`. The matching field of `PrimeCornerMaps` applies to the resulting product at each new prime.
