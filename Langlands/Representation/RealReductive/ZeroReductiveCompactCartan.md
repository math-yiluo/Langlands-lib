# A Cartan subalgebra of `⁰𝔤` inside a Cartan subalgebra of `𝔤`

Module: `Langlands.Representation.RealReductive.ZeroReductiveCompactCartan`.

Let `R : RealReductiveGroup 𝔸 G` be of inner type (`hR`), `R₀ = R.zeroReductive hR` the real
reductive structure on `⁰G`, `𝔥` a Cartan subalgebra of `𝔤` and `𝔱` a Cartan subalgebra of
`⁰𝔤` for `R₀` contained in `𝔥` as a subset of `𝔸`. The module compares the data of `𝔱` for `R₀`
with those of `𝔥` for `R`. Some results assume that `G` has connected real points or that `⁰G` is
connected, as stated below.

## Main results

- `zeroCartanLinearInclusion` (`ι : 𝔱 → 𝔥`), with `coe_zeroCartanInclusion`,
  `zeroCartanInclusion_injective` and `zeroCartanInclusion_mem_lieZeroGroup`: the inclusion of
  `𝔱` in `𝔥`, which lands in `⁰𝔤`.
- `exists_zeroCartanInclusion_eq`: `ι` maps onto `𝔥 ∩ ⁰𝔤` (`exists_mem_cartan_zero_eq`), and
  `exists_zeroCartanInclusion_add`: every `Y ∈ 𝔥` is `ι X + A` with `A ∈ 𝔞_G`.
- `exists_apply_zeroCartanInclusion_ne_zero`: a root of `𝔥` does not vanish on `ι(𝔱)`, because
  it vanishes on `𝔞_G` and is nonzero.
- `cartanRoot_ext_of_zeroCartanInclusion`: two roots of `𝔥` with the same restriction to `𝔱`
  are equal, since they agree on `ι(𝔱)` and on `𝔞_G`.
- `cartanSubgroup_eq_compactCartanSubgroup` (for connected `⁰G`): the Cartan subgroup `B` of `𝔥`
  is `B₀ = R₀.compactCartanSubgroup 𝔱`, the centralizer of `𝔱` in the identity component of
  `⁰G` (`mem_cartanSubgroup_iff_mem_compactCartanSubgroup`). No compactness of `𝔱` is assumed.
- `mem_cartanSubgroup_iff_mem_centralizer` (for connected real points): `B` is its own
  centralizer in `⁰G`. `B` is abelian (`commute_of_mem_cartanSubgroup`), and an element
  commuting with `B` lies in `B` (`mem_cartanSubgroup_of_commute`).
- `normalizer_cartanSubgroup_eq` (for connected `⁰G`): the normalizer of `B` in `⁰G` is the
  normalizer of `B₀` in the identity component of `⁰G`. `cartanWeylGroupEquiv` (for connected
  `⁰G` and connected real points): the Weyl group `W(⁰G, B) = N(B)/B` (`cartanWeylGroup`) is
  isomorphic to the Weyl group `R₀.compactWeylGroup 𝔱 = N(B₀)/Z(B₀)` by `[n] ↦ [n]`
  (`cartanWeylGroupEquiv_mk`), using `Z(B) = B`.
- `eq_cartanRootCharacter_of_rootSpace`: for a root `β` of `𝔥` with one-dimensional root space
  and `b ∈ B`, if `b` acts by a scalar `c` on the root space of `β ∘ ι` in `⁰𝔤_ℂ`, then
  `c = ξ_β(b)`. A nonzero `u` in the root space of `β` differs from the image of some `v₀ ∈ ⁰𝔤_ℂ`
  by a central element (`exists_sub_complexZeroLieInclusion_mem_center`). With `X ∈ 𝔱` such
  that `β(ι X) ≠ 0`, the vector `v = β(ι X)⁻¹ [1 ⊗ X, v₀]` maps to `u` and lies in the root space
  of `β ∘ ι` (`complexZeroLieInclusion_lie`, `complexZeroLieInclusion_injective`). Since
  `Ad(b)` commutes with the inclusion (`complexAdjoint_complexZeroLieInclusion`), `Ad(b) u = c u`,
  while `Ad(b) u = ξ_β(b) u` on the one-dimensional root space
  (`complexAdjoint_eq_cartanRootCharacter_smul_of_finrank_one`).
- `det_adjoint_restrict_eq_zeroReductive`: `det(Ad(n)|_𝔥) = det(Ad(n)|_𝔱)` for `n ∈ ⁰G`
  preserving `𝔥` and `𝔱`. The map `(X, A) ↦ ι X + A` is a linear isomorphism `𝔱 × S ≅ 𝔥`, where
  `S = 𝔥 ∩ 𝔞_G = 𝔞_G` (injective as `⁰𝔤 ∩ 𝔞_G = 0`, surjective by
  `exists_zeroCartanInclusion_add`). Through it `Ad(n)` acts as `Ad(n)|_𝔱` on the first factor
  (`coe_adjoint_zeroReductive`) and trivially on `S`, so the two determinants agree.
- `finrank_pSpace_zeroReductive_add` and `signExponent_zeroReductive`:
  `dim(𝔭 ∩ ⁰𝔤) + dim 𝔞_G = dim 𝔭`, and the split component of `R₀` is `0`
  (`zeroReductive_lieSplitComponent`), so the sign exponent `(dim 𝔭₀ − dim 𝔞₀)/2` of `R₀` equals
  `(dim 𝔭 − dim 𝔞_G)/2` for `R`.
