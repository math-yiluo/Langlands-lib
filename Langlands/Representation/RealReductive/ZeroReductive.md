# The linear real reductive structure on `⁰G`

`Langlands.RealReductive.RealReductiveGroup.zeroReductive` gives the subgroup
`⁰G = R.zeroGroup` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`
the structure `RealReductiveGroup 𝔸 R.zeroGroup` under `hR : R.IsInnerType`.
The subgroup `⁰G` consists of the elements on which every continuous character
`G → ℝˣ` has square one.

## Structure fields

- `dagger` and `dagger_isPositive` are the involution and its positivity proof from `R`.
- `toUnits` is `R.toUnits.comp R.zeroGroup.subtype`. Its `isEmbedding` proof
  composes the inclusion of the subgroup with `R.isEmbedding`.
- `integralWeightBasis` chooses a basis `b` of `R.lieSplitComponent` indexed by
  `Fin d`, with `R.IsIntegralWeightBasis b`, using part (o) of
  `SplitComponentProductStatement` as proved by `splitComponentProduct`.
  The `equations` field is `R.zeroHullEquations b`, consisting of the equations
  of `R`, the commutation equations for the basis vectors `X_i` and the
  equations `χ_i(h)² = 1` with denominators cleared. The `hull` field is the
  subgroup with carrier `H₀ = R.zeroHull b`. Part (o) supplies `equations_le`,
  the subgroup axioms, `mem_hull` and `dagger_mem_hull`.
- Part (ii) identifies `⁰G` with the inverse image of `H₀` under `R.toUnits`,
  giving `range_le`. For `isOpen_range`, the range of the restricted homomorphism
  is the image `R.toUnits '' (R.zeroGroup : Set G)`. Its `subgroupOf` in the
  hull has carrier the inverse image of that image under the inclusion
  `H₀ → 𝔸ˣ`. This is the open set supplied by part (ii). The same part gives
  `dagger_mem_range` by supplying a preimage in `⁰G` of the adjoint of each
  element of the restricted image.

The hull and equations are specified using the chosen integral weight basis.
The subgroup `R.zeroGroup` with its topology, the restricted realization in
`𝔸ˣ` and the involution are independent of this choice. The lemmas
`zeroReductive_toUnits_apply`, `zeroReductive_dagger` and `zeroReductive_hull`
give these field descriptions. `zeroReductive_maximalCompact` identifies the
Cartan-fixed subgroup with `R.maximalCompact.subgroupOf R.zeroGroup` by the
criterion `u† u = 1` on the image in `𝔸ˣ`.

For `GL₁(ℝ) = ℝˣ` in the algebra `ℝ`, the original hull is `ℝˣ`. The subgroup
`⁰G = {±1}` has empty interior there, so the original hull fails the openness
requirement. For `X₁ = 1`, the weight character is `χ₁(h) = h`, giving
`H₀ = {±1}` in which the image of `⁰G` is the whole hull.

## Sources

- N. R. Wallach, *Real Reductive Groups I* (1988), §§2.2.2–2.2.4, printed
  pp. 48–49. Section 2.2.2 defines `⁰G` and gives the split product on `G⁺`,
  the subgroup acting trivially on the Lie algebra centre. The real general
  linear example in §2.2.3 gives `det(g)² = 1`. Section 2.2.4 applies the
  principle of imposing adjoint-invariant algebraic equations to a
  centralizer. Here `splitComponentProduct` supplies the equations and
  openness for the character-square hull.
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), §§0.3.1–0.3.2, printed
  p. 5. Their connected-type condition corresponds to `R.IsInnerType`, and
  they give the direct product with `⁰G` in this setting.
  `borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- The [Library design](../../../notes/representation/real-reductive-groups-design.md)
  (§4, WP2, D1.8 and S1.4) specifies the character-square construction of the
  hull for `⁰G`.
