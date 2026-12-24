# Haar character of Levi conjugation on the inversion subgroup

For a lift \(w\) carrying the split part of \(P\) to that of \(Q\), consider
\[
 C=N_Q\cap wN_{\bar P}w^{-1}.
\]
`reverseUnits` realizes this group inside the units of the ambient real
algebra. Its definition intersects the contraction subgroup for \(Q\)
with the inverse image of the opposite contraction subgroup under
conjugation by \(w^{-1}\). `toUnits_mem_reverseUnits` gives the displayed
membership test on the original group.

The intersection is closed. Testing membership of \(\exp(tX)\) for every
real \(t\) and commuting conjugation with the exponential identifies
its Lie algebra with `reverseSpace` from `ArchimedeanInversionDeterminant`.
The closed subgroup theorem gives `isExpLieAlgebra_reverseUnits`.
Conjugation by \(w^{-1}\) takes the centralizer of the target split part into
the centralizer of the source split part. Hence the target Levi normalizes
both subgroups defining the intersection. This gives the automorphism
`reverseConj` and its adjoint action `reverseAd` on the Lie algebra.

The determinant `reverseDet` is a continuous real character, by taking
matrix coordinates of the adjoint action in a fixed basis. Its lift to
the real units has square one on the zero Levi by the defining character
condition of that subgroup. Thus the absolute determinant there is one.
On the split factor `det_reverseSpace` computes the positive determinant.
Applying `IsExpLieAlgebra.mulEquivHaarChar_normalizerConj` gives
`haarChar_reverseConj` for \(m\) in the zero Levi and \(H\) in the target
split Lie algebra,
\[
 \operatorname{mod}_C(\operatorname{Ad}(m\exp H))
 = \exp\bigl(\rho_Q(H)-\rho_P(w.\mathrm{split}(H))\bigr).
\]
This is the factor for **images** under conjugation. The pushforward
of a Haar measure uses its reciprocal.
