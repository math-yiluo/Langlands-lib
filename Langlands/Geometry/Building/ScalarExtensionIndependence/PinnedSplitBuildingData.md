# Building data over a splitting field on the base change of the pinned torus

Let `k` carry a surjective integer valuation `v` with Henselian valuation ring, let `K/k` be
finite Galois, let `P : GaloisCompatiblePinningData k K G` be a Galois-compatible pinning and
let `B` be building data of `G` over `k` whose maximal split torus has its centralizer
represented by `P.inclusion` (`hj`). This module constructs building data of `G ×ₖ K` on the
split torus `P.torus ×ₖ K`, and Galois-compatible pinnings over larger fields with the same
torus as `P`.

## Statements

- `pinnedSplitBuildingData hv hH P B hj : IntegerValuationBuildingData
  (henselianExtensionValuation hv hH K) (baseChanged k K G)`: the connected reductive group is
  that of the pinning; the maximal split torus is `(P.torus)_K` with inclusion
  `(P.inclusion)_K` (`pinnedSplitBuildingData_S`, `pinnedSplitBuildingData_i`, both `rfl`); the
  apartment class is `normalizedSplitChevalleyApartment hv hH P`; the centralizer datum is a
  choice of an `Ω`-compatible centralizer datum for this class.
- `pinningTorusData P B hj hjc : TorusCentralizerTorusData B.i`: the torus and inclusion of `P`
  as torus data for the centralizer of the maximal split torus of `B`.
- `freshPinningData P B hj L hjc hT`: for a finite extension `L/k` over which `P.torus`
  splits (`hT`), the Galois-compatible pinning over `L` given by
  `TorusCentralizerTorusData.galoisCompatiblePinningData` for `pinningTorusData`.
- `freshPinning P B hj L hjc hT : GaloisCompatiblePinningData k L G`: the same pinning, with its
  torus and inclusion replaced by the (equal) torus and inclusion of `P`, so that
  `(freshPinning …).torus = P.torus` and `(freshPinning …).inclusion = P.inclusion` hold by
  `rfl` (`freshPinning_torus`, `freshPinning_inclusion`). The pinning, torus identification,
  Galois action and simple-root maps are those of `freshPinningData`.

## Construction of the building data

The base change of `P.inclusion` to `K` is a maximal torus that is split, hence a maximal split
torus of `G ×ₖ K` (`IsMaximalTorus.isMaximalSplitTorus`). The group `G ×ₖ K` is quasi-split,
because `P.torus` is a torus representing the centralizer of the maximal split torus of `G`
(`IsSplitTorus.isQuasiSplit_of_torusCentralizer`, `IsQuasiSplit.fieldExtension`). By
`quasiSplitIntegerApartmentExistence` there are an apartment class `D` of `(P.torus)_K` and an
`Ω`-compatible centralizer datum for it. Split apartment classes of a split maximal torus are
unique for an additive order function (`KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus`),
so `D` is the normalized split apartment of `P`, and the centralizer datum is compatible with
that apartment.

`freshPinning` is written as a structure whose `torus` and `inclusion` fields are those of
`P`. This is possible because `pinningTorusData` has these fields, so the corresponding fields
of `freshPinningData` are definitionally the same; the other fields are copied from
`freshPinningData`.
