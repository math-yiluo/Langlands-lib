# Absolute convergence of the induced character distribution integral

For a Levi weight \(a\), `ParabolicPair.leviSliceCharacterIntegrand` is the function
\[
(z,n,k)\longmapsto w(k^{-1}znk)\exp(\rho(H(z)))\,a(z)
\]
on the product of the Levi slice, the nilradical and the maximal compact subgroup.
If \(a\) is locally integrable, the product is integrable. The coefficient of \(a\)
is continuous, and \(zn\) must lie in \(K\,\operatorname{supp}(w)\,K\) wherever it is
nonzero. The closed embedding of the inducing slice and compactness of \(K\)
give compact support in the product coordinates.

`ParabolicPair.integrable_leviConjugationCoordinateIntegrand` uses
`measurePreserving_leviNilradicalLangMap` and invariance of nilradical Haar measure under
inversion. The combined substitution changes \(zn\) in the displayed argument to
\(n^{-1}zn\) and changes the Levi measure by the Lang Jacobian.

`ParabolicPair.integrable_inducedCharacter_mul` takes \(a\) to be the locally
integrable inducing character on the Levi slice. To prove measurability on the
conjugation quotient, the proof restricts \(a\) to the ambient regular slice.
At a Levi-singular point \(a\) vanishes by definition. At a Levi-regular but
ambient-singular point the square-root discriminant identity forces the
denominator of the quotient weight to vanish. The quotient weight thus agrees
everywhere with the one formed from the ambient-regular restriction of \(a\).
The branch integral formula and the strongly regular fibre identity then
give integrability of \(w\Theta_{\mathrm{ind}}\) and identify its integral
with the displayed product integral times the forward Haar scalar.

These are change-of-variables and integrability consequences of
`ParabolicLeviLangSubstitution`, `ParabolicLeviConjugationIntegral`,
`ParabolicDiscriminant`, and `InducingCharacterLeviSlice`. The fibre
identification used here is `leviConjugationFiberSum_eq_inducedCharacter`.
