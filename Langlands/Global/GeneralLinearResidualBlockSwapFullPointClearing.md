# Pointwise clearing from full finite restrictions

The theorem below uses the [two-block setting](GeneralLinearResidualBlockSwapPointClearing.md)
and the full finite restrictions of the two presentations. It does
not require `HasFiniteSliceSpan`.

`HasBlockSwapPointClearing T T' φ` applies `HasPairClearing` to the ordinary
integral `blockSwapPointIntegral` separately at every adelic point. In the
convention for `IsSection`, the second inducing realization is the dual of
`T'`. Thus `IsBlockSwapSelfPair` tests whether the ranks agree and the first
realization is equivalent to this dual. In that case the cleared value on a
sufficiently far right half-plane is the integral times $z-1$. Otherwise it is
the integral itself. Its continuation is analytic at each point with
$\Re z\ge 0$ and polynomially bounded on each strip $0\le\Re z\le b$.
The constants and the half-plane of agreement may depend on the point.

`blockSwapPointIntegral_hasPairClearing_of_local_full` derives this property for
a section with trivial split-centre characters on the two cuspidal data.
The hypotheses include compatible spectral presentations and a finite pair
factor choice, irreducibility and admissibility conditions,
`BlockSwapLocalHolomorphyInputs` and
`HasStandardBlockSwapArchimedeanGrowth` with the indicated archimedean data.

The expansions underlying the pole and growth estimates use the full
finite restrictions via `jointLocalSections_full`, so the section need
only satisfy `IsSection`. The proof starts with `IsSection.exists_isSphericalSectionOutside` and
adjoins the exceptional places of the three presentations used in the
factorization. It chooses compatible rectangular Haar measures with
`exists_completion_haar_heq`. For the pole calculation the set is enlarged
again so the evaluation point is integral outside it. Unitarity passes to
the dual by identifying it with the conjugate realization. The pointwise
pole theorem then gives the required profile by `isBlockSwapSelfPair_iff`.
The local quotient estimate comes from
`blockSwapStandardIntegral_hasRightQuotientContinuation_of_local_full`.
`blockSwapPointIntegral_hasPairClearing` combines these two conclusions
with the boundary estimates for the ordinary integral.
