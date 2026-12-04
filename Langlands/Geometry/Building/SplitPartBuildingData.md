# Building data over a finite separable extension on the split part of a centralizer torus

Let `k` carry a surjective discrete valuation `v` with Henselian valuation
ring, let `ℓ/k` be a finite separable extension, and let `j : T → G` be a
homomorphism from a commutative group scheme `T` into an affine group scheme
`G` of finite type over `k`.

`SplitPartBuildingData hv hH j ℓ` bundles the following data.

* `building`: building data for `G ×ₖ ℓ` over `ℓ`, for the integer-normalized
  valuation `henselianExtensionValuation hv hH ℓ`.
* `splitPart`: a homomorphism from its maximal split torus to the base change
  of `T`.
* `isLargest`: this homomorphism is a largest split subtorus
  (`IsLargestSplitSubtorus`) of the base change of `T`.
* `comp_eq`: followed by the base change of `j`, it is the inclusion of the
  maximal split torus in `building`.

`nonempty_splitPartBuildingData` proves that such data exist when `G` is
quasi-split, `j` is a closed subgroup, and `j` represents the centralizer of
`s ≫ j` for some split torus `S` and some `s : S → T`. The proof takes a largest
split subtorus of the base change of `T`, which exists by
`exists_largestSplitSubtorus_of_isClosedSubgroup`. By
`IsLargestSplitSubtorus.isMaximalSplitTorus_baseChange` it is a maximal split
torus of `G ×ₖ ℓ`. The group `G ×ₖ ℓ` is quasi-split by
`IsQuasiSplit.fieldExtension`. The apartment class and its centralizer datum
come from `quasiSplitIntegerApartmentExistence`, using the surjective
normalized valuation of `ℓ` and its Henselian valuation ring.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.9.2, builds the
building of `G ×ₖ ℓ` on the apartment of `T ×ₖ ℓ` for a maximally split
maximal torus `T` of the quasi-split group `G`. These data provide that
building in the Library's form, with the integer-normalized valuation of `ℓ`.
