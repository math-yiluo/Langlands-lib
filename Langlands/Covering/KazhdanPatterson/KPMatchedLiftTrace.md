# Simultaneous trace transfer for arbitrary covering tests

`kpMatchedLiftTrace` concerns a characteristic-zero nonarchimedean local field $F$ containing a primitive $n$th root of unity, $n>0$, and $r>1$. It assumes `KPMezoAssumptionOne n r c` and the Steinberg construction of the KP cocycle with central kernel, the specified defect character, the Hilbert pairing or its inverse, and determinant twist $c$. Fix local splitting data, a faithful coefficient character, and Haar measures $\nu$ on the cover and $\eta$ on the linear group.

For **every** Schwartz–Bruhat test $\widetilde f$ on the cover there exists one linear Schwartz–Bruhat test whose character distribution for $\eta$ equals the covering character distribution of $\widetilde f$ for $\nu$, simultaneously for all pairs satisfying `IsKPCharacterLift`. The support may meet the singular locus.

Apply `kpMatrixPowerTransfer` to the anti-genuine projection of $\widetilde f$. The resulting ordinary test satisfies `PowerTransfer.AveragedMatch`. Write $p$ for the covering projection and $p_*\nu=s\eta$. The projection is proper and surjective, so this pushforward is Haar. The linear test in the conclusion is the ordinary test multiplied by `kpMatchedTraceScale`, namely

$$s\, |n|_F^r / \mathrm{kpCharacterLiftConstant}(F,r,n,c).$$

The integral argument extends the one in `KPRankTwoLocalMatchingReductionProof`. Local integrability supplies representing functions for both character distributions. Uniqueness of regular character values gives conjugation invariance, coefficient covariance and the fibre relation from `IsKPCharacterLift`. By `kpGoodRegularNonpowers_eq_empty` and `kpGoodRegularSupport`, any regular nonpower has no good lift, so the genuine character vanishes above it. This step uses the full-rank coprimality from Mezo's first assumption. With `kpWeylTorusPowerIntegral`, the hypotheses of `PowerTransfer.integral_transfer` now hold. Its identity, positivity of the lift constant and the change of Haar measure give the stated scaling. The construction of the test precedes the choice of representations.
