# Local Haar pushforward on the subgroup conjugation quotient

Let \(H\) be an exponential Lie subgroup of \(G\). Write \([x,u]\) for the class of \((x,u)\) in `ConjugationQuotient H`, and write \(\Phi([x,u])=x^{-1}ux\). Given a measured space \((B,\tau)\) and a measurable map \(\beta:B\to G\), `ConjugationQuotient.factorizationMeasure` is the pushforward of \(\tau\otimes\mu_H\) by \((t,u)\mapsto[\beta(t),u]\).

Suppose \(\mu_G\) is the pushforward of \(\mu_H\otimes\tau\) by \((a,t)\mapsto a\beta(t)\), with \(\mu_H\) and \(\mu_G\) invariant on both sides. The function
\[
 [x,u]\longmapsto
 \left|\det\!\left(1-\operatorname{Ad}(u^{-1})
               \mathrel{\big|}_{\mathfrak g/\mathfrak h}\right)\right|
\]
is continuous. Conjugation by an element of \(H\) intertwines the adjoint endomorphisms on the quotient Lie algebra. The signed determinant therefore descends to `subgroupOrbitDenominator`, and `subgroupOrbitDensity` is its absolute value as an extended nonnegative real.

`lintegral_subgroupOrbitSlice` uses uniqueness of the subgroup slice and invariance of \(\mu_H\) under conjugation to transfer an integral in the subgroup coordinate to one along the left coset in the translation chart. Integration over \(B\) then recovers the ambient Haar integral through the factorization of \(\mu_G\). In `measure_subgroupOrbitChart_image`, the determinant identity from `SubgroupConjugationJacobian` converts the Haar density for the translation chart to that for the conjugation chart. This gives the weighted quotient measure of each measurable subset of the chart as the ambient Haar measure of its image.

`exists_subgroupOrbit_pushforward` applies this calculation where the transverse denominator is nonzero and \(\mu_G\) is Haar. It produces an open neighbourhood \(S\) of the quotient point on which \(\Phi\) is an open embedding. The pushforward of the weighted quotient measure restricted to \(S\) is \(\mu_G\) restricted to \(\Phi(S)\). The calculation extends the slice argument for the Cartan subgroup in `ConjugationPushforward`.
