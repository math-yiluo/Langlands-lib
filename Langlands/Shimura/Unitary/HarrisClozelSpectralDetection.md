# Detecting the original summand in the division spectrum

`RealBaseFactorization.DetectsInfinite` requires integrability of the infinite test, trace class of its integrated action, and a nonzero trace after composition with the intertwiner of the factorization.

## Origin and proofs

`exists_detected_part` applies to a spectral test with the canonical twist, the pullback of that infinite test, and the division functions of a detecting family. The finite exceptional set must consist of the CM places above a set containing the bad places of the factorization. The full twisted action must be trace class.

`TraceSpectrum.exists_subrep_eq` identifies the unique closed copy of the transferred summand in the decomposition. After this identification its coefficient is the compression weight by definition. Every real-subfield place in the exceptional set satisfies `DetectingFamily.detects`, so `compressionWeight_ne_zero_of_cm` gives the required nonvanishing.

`HasFiniteTransferAtPair.split_factors` assumes that both division places are exceptional. Away from the exceptional set the given split transfer supplies a chart and an equivalence with a finite constituent. `TraceSpectrum.localEmbedding` exhibits the spectral factor as another constituent of the same summand. Composing with `closedIrreducibleFiniteConstituentUniqueness` gives split transfer for this factor in the same chart.
