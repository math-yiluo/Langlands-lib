# Descent from compatible spectra and a detecting family

`TraceChartMaps.HasDivisionSelection L w` means that `L.division w` is the first factor of a `DivisionSelectionTests` pair for an admissible representation, with the Haar measure used in that pair fixed to `Measure.haar`.

`TraceChartMaps.hasUnitaryDescent_of_spectra` proves `HasUnitaryDescent` given compatible division and unitary spectra, chart maps, a factorization over the real subfield, the finite and infinite transfers, and the specified weight, test, measure, level and support data. The hypotheses include the two-place division condition, selection at the chosen place, regular support at the auxiliary place and compatibility of the exceptional sets. The same detecting family determines the finite tests and the local factors of the factorization.

## Origin and proof

Use `DetectingFamily.regular` at the auxiliary place and `exists_signatureSpectrum` to obtain a pair of spectral tests satisfying comparison. The selection equality gives supercuspidal support by `supercuspidalSupport_of_selection`. The infinite transfer gives detection by `detectsInfinite_signature`. The identity `signatureDivision_infinite` puts the infinite test into the coordinates required by `exists_finiteDescent`.

That theorem gives one part of the unitary spectrum with nonzero coefficient and finite descent. Comparison gives trace class for its test. Now `hasUnitaryDescent_of_signatureCoefficient` yields all cohomological requirements together with finite descent on the same summand.
