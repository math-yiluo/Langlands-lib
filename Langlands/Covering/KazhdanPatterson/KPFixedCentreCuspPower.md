# Supercusp factors under finite power transfer

`KPTraceCoverData.CuspidalStarPullback` requires the ordinary star pullback of a covered function to have zero integral on every two-sided translate of each proper standard unipotent radical, for every Haar measure on that radical. `HasCoverCuspFactor` says that in the twisted local coordinates the covered factor is a supercusp form, with the analogous vanishing for every subgroup projecting isomorphically onto such a radical. The topology in those coordinates comes from the specified local splitting data. Both conditions use Borel measures.

`exists_cuspPowerFactors` uses the construction of `exists_powerFactors` to keep these conditions separate. Fix the two central Haar measures and the covered group Haar measure. The theorem chooses an ordinary group Haar measure and two nonzero trace multipliers uniformly for all compatible characters with the ordinary character trivial on positive real ideles and all Schwartz–Bruhat tests $u$ supported over regular powers.

The resulting ordinary and covered factors are locally constant local tests. Their central averages match on powers and have regular elliptic support if $u$ is supported over elliptic powers. Before averaging, the ordinary factor is supercuspidal if `CuspidalStarPullback` holds for $u$. The covered factor satisfies `HasCoverCuspFactor` if $u$ is a covered supercusp form. This allows the two vanishing conditions to be used at distinct places of a tensor.

## Proof

The ordinary factor is a scalar multiple of the star pullback. The covered factor comes from the anti-genuine projection, which preserves vanishing by `kpTraceProjectedFactor_supercusp`. Pulling the constant scalars out of each integral proves both implications.

For `RealizesPowerTraces`, `distribution_antiGenuineProjection` gives the trace on every genuine admissible representation. On a pair satisfying the character lift identity, `kpTrace_of_characterLift` supplies the ordinary group measure and the transfer factor $D$. If the two function scalars are $a_0,b_0$, the trace multipliers relative to the covered test $u$ are $a_0/D,b_0$. Nonvanishing follows from positivity of the scalars and `kpTraceTransferFactor_ne_zero`.
