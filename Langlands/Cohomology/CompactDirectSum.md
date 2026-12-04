# Cohomology of locally finite families on compact Hausdorff spaces

`lsum_cohomology_bijective` states that for a module sheaf `G` on a compact Hausdorff space `X`,
an index type `B` and every degree `n`, the maps induced on ordinary cohomology by the
inclusions `singleNat b : G ⟶ LocallyFiniteSum.sheaf B G` of the members assemble to a bijection
from `B →₀ Hⁿ(X, G)` to `Hⁿ(X, LocallyFiniteSum.sheaf B G)`. Thus ordinary cohomology commutes
with direct sums on compact Hausdorff spaces.

## Construction

Let `I` be an injective resolution of `G`. `sumComplex B I` is the complex of locally finite
families of its terms, with augmentation `sumι` from the sheaf of locally finite families of
`G`. It is a resolution (`quasiIso_sumι`): exactness in every degree is
`LocallyFiniteSum.exact_map`, and the augmentation is a monomorphism because a monomorphism of
sheaves is injective on sections (`mono_map_of_mono`). `singleChain I b` is the cochain map from
`I` given by the inclusions of the members; it lies over `singleNat b` (`ι_singleChain`).

## Proof

On a compact Hausdorff space the terms of `sumComplex B I` are `c`-soft
(`LocallyFiniteSum.isCSoft_sheaf` with `isCSoft_of_injective`), hence acyclic for ordinary
cohomology (`isZero_sumComplex`). The Library's `acyclicResolutionComparisonStatement` then
shows that the comparison maps `AcyclicResolution.resolutionComparison` of `I.ι` and of `sumι`
are isomorphisms. `AcyclicResolution.resolutionComparison_naturality` identifies the map induced
by `singleNat b` with the homology of global sections of `singleChain I b`. Global sections of
`sumComplex B I` are the finitely supported families of global sections of `I`
(`globalComplexIso`, from `LocallyFiniteSum.globalEquiv`), under which `singleChain I b`
becomes `FinsuppHomology.singleChain` (`singleChain_globalComplexIso`). The statement then
follows from `FinsuppHomology.lsum_homologyMap_bijective`; `bijective_lsum_comp` handles the
composition with the isomorphisms.
