# The shifted two-block packet pairing from full finite restrictions

The theorem below uses the [two-block setting](GeneralLinearResidualBlockSwapPacketClasses.md)
and the full finite restrictions of the two presentations. It does
not require `HasFiniteSliceSpan`.

`blockSwapImaginaryIntegrand` gives the imaginary-axis term for each Weyl class in the two-block packet identity. At the swap index it uses the continued compact Levi pairing. The other classes use the constant identity pairing. `integrable_blockSwapImaginaryIntegrand` applies the imaginary-line integrability of the Gram shift in the first case and the constant scalar shift in the second.

## Packet identity

`exists_blockSwapPacketGramIntegrand_shift_of_local_full` takes a split-centre trivial pair, a section spherical off a finite set, the specified cuspidal presentations and finite factors, and compatible measures. It assumes the component and local factor conditions, `BlockSwapLocalHolomorphyInputs` and `HasStandardBlockSwapArchimedeanGrowth` for the specified pair and units. The target test is automorphic, and both inducing functions are cuspidal at their indices and equivariant under their split components.

For a given numbering of the target relative simple roots, the theorem chooses common coordinates, target contour, Weyl enumeration, directions, positive scalar $c_J$, continuation $M$ and thresholds. For all sufficiently far right source contours and all smooth compactly supported profile pairs, the packet product and each imaginary-axis term are integrable. The difference between the norm-one packet integral and the imaginary-axis sum with its factor $c_J$ is
$$
c_J\,\overline{W_i(1)R},
$$
where $i$ denotes the swap, $W_i$ its profile weight and $R$ the residue numerator at one. If the difference is nonzero, the two ranks agree and the multiset of line classes at one is exactly the two Speh twists of the first cuspidal realization. The identity concerns these inducing sections and packets. It does not assert that every discrete summand is detected by such a difference.

## Derivation

On the finite-dimensional span given by `exists_finiteDimensional_blockSwapIntertwiningLineSpan`, apply `blockSwapIntertwiningLinePoleProfile_of_local_full`. Contragredient uniqueness expresses the pole condition as `IsBlockSwapSelfPair`. The split-centre conditions supply unitarity, also for the dual via the conjugate realization. The pointwise quotient continuations follow from `blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full`. Use these inputs in `exists_blockSwapPacketGramIntegrand_shift` and distribute the positive scalar across the sum and residue. A zero residue would give equality with the imaginary-axis sum. The nonzero case therefore follows from `blockSwapLineClass_multiset_of_residue`.
