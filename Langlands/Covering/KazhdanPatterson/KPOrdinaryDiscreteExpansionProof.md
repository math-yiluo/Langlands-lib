# Ordinary word sums without a distinguished cusp

`outsideEigen_isobaric` treats the two cases of the argument in
`KPRankTwoOrdinarySupport` (Lean name
`RankTwoMoments.other_blocks`). For a cuspidal summand, take a realization
and spectral presentation. The embedding of the realization intertwines
local actions. Apply `standardHeckeScalar_eq_of_intertwiner` to the spherical
character on the summand. The standard scalars determine the eigenvalues,
so the presentation gives the required one-block product. Otherwise
`generalLinearResidualHeckeCharacter` supplies the blocks and identifies
their product with the spherical Euler polynomial almost everywhere. In
both cases `KPIsobaricBlockProduct.isobaric` supplies the datum.

`ordinaryCoeff_hasSum` adapts the Hilbert sum calculation in
`KPRankTwoOrdinaryMomentsProof`. Pull the summands back to the discrete
subspace. Orthogonality is inherited and the closed span maps onto the
discrete subspace since its image is closed and contains each summand.
Apply `hilbertSum_trace_hasSum_comap` to the compressed operator.

In `kpOrdinaryDiscreteExpansion`, choose all outside pairs by
`exists_outsideEigen` with its uniform bound. For a word inserted on the
left, `discrete_word_traceClass` permits the full sum. By `coeff_word` and
`coeff_zero` each term off the outside spherical family is zero. Restrict
the sum to the family by injectivity of its inclusion, then use `coeff_word`
again to obtain the asserted weights.
