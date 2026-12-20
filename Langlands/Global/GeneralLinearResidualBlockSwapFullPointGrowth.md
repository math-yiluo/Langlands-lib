# Quotient growth from full finite restrictions

The theorem below uses the [two-block setting](GeneralLinearResidualBlockSwapPointGrowth.md)
and the full finite restrictions of the two presentations. It does
not require `HasFiniteSliceSpan`.

`HasStandardBlockSwapArchimedeanGrowth T T' aR aC` requires `HasBlockSwapArchimedeanQuotientGrowth` for the normalized families in each standard presentation for the specified units. The underlying real and complex blocks must realize the respective place parameters of $T$ and the dual of $T'$. The condition ranges over the parameter witnesses in `IsNormalizedPresentationWith`.

`blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full` applies this condition to a section of the pair, spherical away from a finite set. It uses triviality of the split central characters, the finite pair factor choice, the hypotheses on the local components and local factors, and the specified measures. At any adelic point the standard integral along the block-swap line agrees sufficiently far to the right with a meromorphic function having right quotient growth. The half-plane and growth witnesses may depend on the point.

## Derivation

Enlarge the finite set to include the nonintegral places of the point using `exists_isIntegralOutside`. Sphericity persists under enlargement. Use `blockSwapCompletedNormalizedValue_meromorphicEq_standard_of_isIntegralOutside_full` to choose archimedean data and compare the completed normalization with a constant multiple of a global normalized value. The completed pair function, its simple pole profile and vertical strip bound come from `cuspidalPairPole`. The partial pair function comes from `cuspidalPairBoundaryNonvanishing`.

The place parameter conditions give irreducibility and admissibility of the standard blocks by the real and complex standard pair lemmas. This supplies admissibility after permutation. Apply the archimedean growth hypothesis to the normalized presentations in the comparison. Then `hasRightQuotientGrowth_blockSwapGlobalNormalizedValue` controls the global expression. Equality of punctured germs gives equality off a discrete set, so the same quotient estimate holds for the completed normalization. Finally `hasRightQuotientGrowth_of_completedPair_quotient` restores the rank-one scalar. This argument derives growth independently of any holomorphy assertion for the normalized operators on the closed half-plane.
