# Factorwise product measures in boost coordinates

`unitaryLieFactorProductMeasure` transports a product of measures on the
signature groups \(U(p_i,n-p_i)\) to the unitary group of the product matrix
algebra. Here the displayed signature uses \(p_i\) truncated at \(n\), as in
`signatureUnitary`.

The product boost is the composite of the component boost homeomorphisms
with the inverse factor equivalence. Each component map preserves sigma
finiteness because it is a measurable equivalence. The formula for the
pushforward of a finite product measure then gives
`unitaryLieBoostHaar_eq_factorProductMeasure`. When the compact factors
carry Haar measure, each component pushforward is Haar by
`isHaarMeasure_signatureBoostStandardHaarMeasure`. The product and its
transport through the group isomorphism are Haar as well.
