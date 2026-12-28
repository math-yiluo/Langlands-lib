# Matching the relative scalar after restriction

The comparison of normalizations in Mœglin–Waldspurger I.6.3 (13), p. 164, motivates this derived reduction for the covering Levi. It concerns the relative scalar, before the two extension values enter the multiplier.

Use an extension of the geometric pinning and a pullback for a restriction of the Lie splitting. Require conjugation compatibility for the extended pinning, local constancy of the smaller pinning cochain and regularity equivalent to local constancy on the smaller geometric complex. The pullback supplies one direction of this equivalence. The smaller pinning satisfies conjugation compatibility because projection through the larger covering group gives the same adjoint action. Local constancy is preserved under division.

With a projection of the Weil data and a pairing for the smaller complexes, `reduced` builds a `CoveringLevi.MatchedPinning` on the same matched roots. It uses the restricted splitting, the pulled back embedding and the character of the smaller kernel obtained from the pairing. In particular the Lie root product is still the one specified by the given root match.

Assume the pairings are natural for the two maps of complexes and the larger relative cochain is regular. `relative` applies `RelativeCoverMap.relativeConstant` to the geometric comparison with its stabilizer offset and to the dual projection. This identifies the larger relative constant with the smaller matched scalar at exactly the same semisimple point. The leading root term and type-three correction are common. The comparison uses only the kernel map of the orbit embedding, independently of the leading unit passed to the auxiliary splitting comparison.

`of_frobenius` gives value one under the Frobenius test for the smaller pinning. `normalized` gives the same result under a realization of that pinning with the same Weyl bundle as a normalized unramified reference. These are conditional routes to normalization. The construction of the test or realization is separate.
