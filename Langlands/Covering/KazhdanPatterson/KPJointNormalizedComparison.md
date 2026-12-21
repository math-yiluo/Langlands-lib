# Comparing discrete traces with different Haar factors

`RankTwoMoments.HasNormalizedComparison` compares a genuine trace $T$ and an
ordinary trace $U$ for all pairs of tests in a relation $P$. A single nonzero
scalar $r$ must make $rT-U$ a `SpectralCorrection` on each matching pair.
Thus the correction may vary with the tests, while $r$ is fixed before either
test or the outside word is chosen.

Write $s_l$ for `jointMomentScale`, $d,z$ for the nonzero ordinary and covering
normalizations, and $A,B$ for the respective raw periods. The lemma
`HasNormalizedComparison.of_periods` assumes the two spectral asymptotics of
$s_l d A$ and $s_l z B$ and a zero-discrete-part asymptotic for the geometric
difference $s_l(A-nB)$. For the covering degree $n>0$, take $r=nd/z$. Then

$$r s_l z B-s_l d A=-d s_l(A-nB).$$

`SpectralAsymptotic.scale` and `SpectralAsymptotic.compare` give the claim.
This derivation keeps the geometric and spectral slopes arbitrary and permits
fixed character pairs as well as continuous lines.

`KPRankTwoSelbergMoments.of_normalized` multiplies the genuine coefficients by
$r$. The absolute summability and word sums follow by scalar multiplication.
`KPRankTwoSelbergMoments.of_correction` then supplies the mixed moments with
the same ordinary detecting coefficient and the same genuine parameters.
