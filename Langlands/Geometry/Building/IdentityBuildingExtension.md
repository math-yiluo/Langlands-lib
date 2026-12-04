# The identity member of scalar extension of buildings

The quantifier in `IntegerValuationBuildingData.IsAbsolutelySpecial` ranges
over every finite separable extension `ℓ/k`, and the trivial extension
`ℓ = k` is one of them. This module gives the canonical member of a
scalar-extension family at `ℓ = k` and shows that it detects ordinary
specialness.

## Comparison of rational points

`identityScalarChangeIso G` is the isomorphism `G ≅ G ×ₖ k`, the inverse of
`selfBaseChangeIso k G`.

* `rationalPoints_map_selfBaseChangeIso_rationalExtend`: the projection
  `G ×ₖ k → G` takes the extension `rationalExtend k k G g` of a rational
  point back to `g`. Both sides are compared in coefficient form, where the
  extension along the identity of `k` is the identity map.
* `rationalPoints_map_selfBaseChangeIso_inv` and
  `rationalPoints_map_identityScalarChangeIso`: on rational points the
  inverse comparison, which is the forward map of `identityScalarChangeIso G`,
  is `rationalExtend k k G`.

## The identity extension

`FiniteSeparableBuildingExtension.identity hv B` is the following
`FiniteSeparableBuildingExtension B k` for building data `B` over a field
with a surjective discrete valuation `v`.

* Its valuation is `v` and its ramification index is `1`.
* Its target is the transport `B.mapIso (identityScalarChangeIso G)` of `B`
  along the comparison isomorphism.
* Its embedding is the reduced-building equivalence
  `B.mapIsoReducedBuildingEquiv` of that transport. Its equivariance for
  `rationalExtend k k G` follows from the equivariance of the transport and
  the comparison on rational points above.

`FiniteSeparableBuildingExtension.identity_isSpecialPoint_iff` states that a
reduced point is special in the target exactly when it is special in `B`.
This is `IntegerValuationBuildingData.isSpecialPoint_mapIso_iff`.

`IntegerValuationBuildingData.IsAbsolutelySpecial.isSpecialPoint_of_identity`
applies this to a family `F` whose member at `k` is the identity extension.
An absolutely special point for `F` is then special in `B`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Definition 7.11.1(2),
calls a point absolutely special when it is special in the building over
every finite separable extension. The extension maps of §7.9.2 are the
identity when the extension is trivial, so an absolutely special point is in
particular special. The results here give that consequence for a family whose
member at `k` is the canonical identity extension.

The coefficient comparison for the identity field extension is `baseChangeCoeffEquiv_self`. [Comparison on unramified points](Kottwitz/UnramifiedZeroPointsMapProof.md)
