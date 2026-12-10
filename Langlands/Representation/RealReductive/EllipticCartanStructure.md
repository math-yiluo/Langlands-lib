# Cartan subalgebras, `⁰𝔤` and the split component

Module: `Langlands.Representation.RealReductive.EllipticCartanStructure`.

For `R : RealReductiveGroup 𝔸 G` of inner type, with Lie algebra `𝔤`, `⁰𝔤 = R.lieZeroGroup` the
Lie algebra of `⁰G` and `𝔞_G = R.lieSplitComponent` the split central part, this module relates a
Cartan subalgebra `𝔥` of `𝔤` (`IsCartanSubalgebra`) to the decomposition `𝔤 = ⁰𝔤 ⊕ 𝔞_G` and
its Cartan subgroup `B = R.cartanSubgroup 𝔥` (the centralizer of `𝔥` in `⁰G`) to the real
reductive structure `R₀ = R.zeroReductive hR` on `⁰G`.

## Main results

- `lieSplitComponent_le_cartan`: `𝔞_G ⊆ 𝔥`. The split component is central, so it normalizes
  `𝔥`, and a Cartan subalgebra is self-normalizing.
- `exists_add_lieSplitComponent`: every `Y ∈ 𝔥` is `Y₀ + A` with `Y₀ ∈ 𝔥 ∩ ⁰𝔤` and `A ∈ 𝔞_G`.
- `cartanRoot_apply_eq_zero_of_mem_lieSplitComponent`: a root of `𝔥` vanishes on `𝔞_G`, which
  is central.
- `coe_cartanZeroExp`, `cartanZeroToCartan_mem_lieZeroGroup` and
  `exists_cartanZeroToCartan_eq`: the map `cartanZeroExp` from `𝔥 ∩ ⁰𝔤` to `⁰G` (defined in
  `InvariantIntegralRegularityStatement`) is the exponential of `G`, and the elements of `𝔥`
  lying in `⁰𝔤` are exactly the images of `𝔥 ∩ ⁰𝔤`.
- `coe_adjoint_zeroReductive`: `Ad(g)` on `⁰𝔤` for `R₀` is `Ad(g)` of `G`.
- `exists_mem_cartan_zero_eq`: if a Cartan subalgebra `𝔱` of `⁰𝔤` for `R₀` lies in `𝔥` (as
  subsets of `𝔸`), then `𝔥 ∩ ⁰𝔤 ⊆ 𝔱`. Every element of `𝔥 ∩ ⁰𝔤` commutes with `𝔱`, so it
  normalizes `𝔱` and lies in it.
- `mem_cartanSubgroup_iff_mem_compactCartanSubgroup`: if `⁰G` is connected and `𝔱 ⊆ 𝔥` is such
  a Cartan subalgebra of `⁰𝔤`, then the Cartan subgroup `B` of `𝔥` is
  `R₀.compactCartanSubgroup 𝔱`, the centralizer of `𝔱` in the identity component of `⁰G`.
  Since `⁰G` is connected, its identity component is all of `⁰G`
  (`connectedComponentOfOne_eq_top`). An element of `⁰G` that centralizes `𝔥`
  centralizes `𝔱 ⊆ 𝔥`. Conversely, one that centralizes `𝔱` centralizes `𝔥 ∩ ⁰𝔤 ⊆ 𝔱`
  (`exists_mem_cartan_zero_eq`) and the central `𝔞_G`, hence `𝔥 = (𝔥 ∩ ⁰𝔤) + 𝔞_G`.
- `exp_smul_mem_cartanSubgroup`: `exp(tY) ∈ B` for `Y ∈ 𝔥 ∩ ⁰𝔤` and real `t`.
- `mem_cartanSubgroup_of_commute`: every element of `⁰G` commuting with `B` belongs to `B`, that
  is, the centralizer of `B` in `⁰G` is contained in `B`. (The reverse inclusion needs `B` to be
  abelian, which is not assumed here.) An element `g` commuting with every element of `B`
  satisfies `g exp(tY) g⁻¹ = exp(tY)` for `Y ∈ 𝔥 ∩ ⁰𝔤`; differentiating at `t = 0` gives
  `Ad(g) Y = Y`. It also fixes the central `𝔞_G`, hence all of `𝔥`.
