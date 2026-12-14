# Uniform comparison for unitary supercuspidals of adjacent ranks

`LeviUniformUnitarySupercuspidalAdjacent` asks for a common scalar additive Haar measure inducing the intertwining Haar measure in ranks \(r=m+1\) and \(r+1\), smaller first. The two Jacquet measures are induced from the given self-dual measure. The comparison is for all generic unitarizable supercuspidal pairs in the given representation universe and every central character of the larger block.

`leviUniformUnitarySupercuspidalAdjacent` proves the assertion at additive conductor zero. Choose the measure and constant \(\kappa>0\) of `exists_adjacentNormalization`. Scale the scalar self-dual measure by the positive \(r(r+1)\)-th root of \(\kappa^{-1}\), so the entire intertwining rectangle is scaled by \(\kappa^{-1}\). Both choices precede the representations.

Choose nonzero Whittaker functionals and vectors with nonzero evaluations. Normalize both invariant positive forms by the supercuspidal Whittaker pairing theorem. The second pairing gives the compact scalar cover, and the first realizes the Hermitian dual functional. Transport of the larger rank along \(1+m=m+1\) puts the gamma equation from `exists_reflectedPairGamma` in the form required by `HasAdjacentExchangeGamma`.

Start with the coefficient \(C\) for three measures induced from the scalar self-dual measure. Compare `adjacentStableCoefficient_reflection` with the gamma product of `HasReflectedPairGamma`. Cancelling the reflected gamma factor and the smaller central sign gives
\[
 \kappa C=\omega_2(-1)^r G,
\]
where \(G\) is the symmetric JPSS factor for \(\pi_1\times\pi_2^\vee\). The coefficient scaling law identifies the left side with the coefficient for the chosen intertwining measure.
