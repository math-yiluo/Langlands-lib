# Nonvanishing of the regrouped compression trace

`RealBaseFactor.Detects` means that the twisted distribution with the specified local intertwiner and the default Haar measure is nonzero on the given test. For a representation in local coordinates, `RealBaseFactor.ofChart` packages the pulled-back occurrence. By `detects_ofChart`, pulling back a test with nonzero twisted distribution in those coordinates gives a detecting test.

`RealBaseFactorization.compressionWeight_ne_zero` applies to a product test as in `RealBaseFactorization.trace`, under its integrability and trace-class hypotheses. If the infinite twisted trace is nonzero and the tests at every finite place in the chosen set detect their respective factors, the twisted compression trace of the original CM summand is nonzero.

## Origin and proof

Haar proportionality and `twistedDistribution_smul_measure` imply that vanishing for one Haar measure would give vanishing for any other. This gives the change of normalization for the coordinate formula `twistedDistribution_comp_equiv`. For the intertwiners, `exists_twistedDistribution_eq_smul_of_equiv` applied to the identity equivalence expresses the distribution for the chosen intertwiner as a scalar multiple of the distribution for the intertwiner in the factorization. Thus the latter cannot vanish on a detecting test. The result follows by multiplying these nonzero values with the archimedean trace and the nonzero constant in the factorization.
