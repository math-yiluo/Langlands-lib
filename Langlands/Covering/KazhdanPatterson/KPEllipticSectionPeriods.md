# Regular elliptic periods of split averages of tensor tests

Let the ordinary and covering tests come from `KPSectionTensorPair`. The compactly supported continuous functions `linearWindowTest` and `coverWindowTest` are their split averages with normalization parameter one on both sides. In rank at least two, under Mezo's first assumption, `KPSectionTensorPair.elliptic_periods` proves equality of the two regular elliptic sums over the finite class supports for all sufficiently large compact windows. The windows and compatible quotient measure are as in `KPEllipticCutoff`.

The matching assumptions are `kpTraceFiniteMatch` at all finite places and, for each regular elliptic power, the existence of a compatible star family with matching at infinity on every pair of corresponding split slices. There is no requirement that the tests vanish off regular elliptic elements. No assertion about the other classes is made.

## From local integrals to class sums

1. `kpSectionTensorRelation_of_match` gives the orbital identity with the split Haar scalar using the two slice translations. The finite matching condition applies unchanged on these slices. Anti-genuineness of the covering average follows from the transformation of the local factors.
2. `KPSectionOrbitRelation.eventually_period` identifies the orbital identity at each root with an identity of stabilized periods. The power orbit extension puts both terms on the same ordinary orbit quotient.
3. `kpRootOrbitalSum.of_section` compares the stabilized periods at each scalar translate with the corresponding translated test at a single root. Compactness of the rational centralizer quotient and positivity of its measure permit cancellation of the common covolume. Each translate contributes the same multiple of the covering orbital integral. Their sum introduces the number $n$ of rational roots of unity.
4. `kpSectionSplitScale_cancel` computes $n\,\mathrm{kpSectionSplitScale}(n,\alpha)=1$ by comparing the two formulas for the power substitution in multiplicative Haar measure on the positive reals. An indicator of a compact neighborhood of one has nonzero integral, so this identifies the scalar. The summed orbital identity now gives the class comparison by `KPTraceCoverData.elliptic_period_comparison`.

## Archimedean signs

In rank $r+1$ with $r>0$, specializing `KPMezoAssumptionOne` at $2$ gives $\gcd(n,2)=1$. Thus $n$ is odd and `kpTraceStarFamily_of_odd` gives the constant star family with value one. The corollary `elliptic_periods_of_trivial_sign` therefore needs only `KPSectionInfiniteSlices` at infinity.
