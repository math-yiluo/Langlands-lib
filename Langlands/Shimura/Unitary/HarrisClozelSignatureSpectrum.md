# Spectral tests for the signature comparison

`TraceChartMaps.unitaryPrimeTest` takes the product of the unitary factors of a detecting family over the real subfield places above a rational prime. The order of these factors is given by the chosen equivalence at the prime. `finiteUnitaryProduct_regular` supplies local constancy and compact support.

## Origin and proof

`exists_signatureSpectrum` combines `TraceSpectrum.ofFactors` with `comparison_of_regularMatching`. It assumes compatible levels and the good-level identifications off the exceptional set, the signature tests, the size or signature condition, quasi-splitness at nonsplit places and regular support at a specified split place over an exceptional prime. The place can be specified independently of the ordering, by surjectivity of the equivalence.

The division test uses the given division factors with the canonical twist, and the unitary test uses the prime products with identity twist. The signature extensions give the two prescribed infinite products. The bounds on fixed dimensions follow from `division_dim` and `unitary_dim`. Finally the matching of the detecting family together with the specified support gives the regular matching required for the comparison.
