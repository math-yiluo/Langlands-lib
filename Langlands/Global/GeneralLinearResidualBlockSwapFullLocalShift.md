# The two-block Gram shift from full finite restrictions

The theorem below uses the [two-block setting](GeneralLinearResidualBlockSwapLocalShift.md)
and the full finite restrictions of the two presentations. It does
not require `HasFiniteSliceSpan`.

`IsBlockSwapSelfPair T T'` says that the ranks agree and the first inducing realization is equivalent to `dualRealization T'`, the second inducing realization. By uniqueness of the contragredient and transport through an equivalence, this is precisely the equal-rank contragredient condition for the pair function of $T,T'$.

`exists_blockSwapCompactLeviPairingOnLine_gramShift_of_local_full` gives `HasBlockSwapGramShift` for the compact Levi pairing with a cuspidal automorphic target test. In particular, the residue term is zero unless the inducing realizations are equivalent. Equivalence by itself gives no nonvanishing conclusion for an individual test.

The theorem assumes trivial split central characters, cuspidal presentations with the indicated finite component and factor conditions, a finite pair factor choice and compatible measures. The source is a section spherical off a finite set containing the exceptional places. The two analytic inputs are `BlockSwapLocalHolomorphyInputs` and `HasStandardBlockSwapArchimedeanGrowth` for the designated pair and units in the latter condition.

## Derivation

Triviality on the split centre gives unitary central characters. The dual also has unitary central character since it is equivalent to the conjugate by `RankinSelbergGlobal.SelfPair.conjugate_isContragredientOf` and uniqueness. Use `exists_finiteDimensional_blockSwapIntertwiningLineSpan` to choose a right half-plane and apply `blockSwapIntertwiningLinePoleProfile_of_local_full` there. Independently `blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full` gives growth at each point. These are the two inputs to `exists_blockSwapCompactLeviPairingOnLine_gramShift`, which puts the residue and both absolutely convergent integrals in the Gram coordinate.
