# Proof of simultaneous normalized transfer in rank two

`kpRankTwoNormalizedTransfer` first identifies `KPRankTwoMatching` with
`KPStarOrbitalMatch` on anti-genuine tests. Each summand of the kernel average
is the original test value, and the primitive root hypothesis gives exactly
$n$ summands. For even $n$, `kpRankTwoOrbitalTransfer` supplies a match for
that average. For odd $n$, the sole index in `KPMezoAssumptionOne` is $2$,
and coprimality with $2$ and the twist-zero centre calculation give the two
conditions of `kpMatrixPowerTransfer`.

For an arbitrary match, put $\lambda=p_*\nu$, where $p$ is the projection.
This is Haar by properness and surjectivity. Use local integrability on both
groups to integrate the character functions against the compactly supported
tests. The proof applies `RankTwoMatching.integral_transfer` with the torus
power formula `kpWeylTorusPowerIntegral`. Conjugation invariance and the
coefficient action follow by uniqueness of character values. On a regular
nonpower the covering character vanishes, since `rankTwo_good_regular_power`
forces every good regular element to project to a power. On regular powers
the required sum is exactly the lift relation, again by uniqueness of local
values.

The integral identity gives $d$ times the covering trace equal to
$|n|_F^2$ times the ordinary trace with measure $\lambda$, where $d$ is the
positive lift constant. Substitution of $\lambda=s\mu$ and cancellation of
$d$ put `kpMatchedTraceScale` on the ordinary test. This adapts the rank-two
integral argument of `kpRankTwoLocalMatchingReduction` with the measure
normalization of `kpLiftTrace_of_averagedMatch`.
