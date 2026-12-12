# The prefactor of the Levi reduction formula is bounded

Module `Langlands.Representation.RealReductive.InvariantIntegralLeviPrefactor`.

Let `𝔥` be a θ-stable Cartan subalgebra and `P = MAN` a parabolic pair whose split component
is `𝔞 = 𝔥 ∩ 𝔭` (hypothesis `hSplit`). In Levi coordinates an element `h` of the Cartan subgroup
`H` is `h = t · exp Y` with `t` in the Cartan subgroup `T` of the Levi Cartan of `⁰L`
(`leviCartan`) and `Y ∈ 𝔞 ∩ ⁰𝔤` (`splitZeroPart`). The Levi reduction formula
(`InvariantIntegralLeviReductionStatement`) carries the prefactor `z e^{−ρ_P(Y)} / w`, where
`(h, z)` lies in the ρ-cover of `H` and `(t, w)` in the ρ-cover of `T`.

## Main result

`ParabolicPair.exists_bound_levi_prefactor`: let `R` have connected real points and let `Φ`
be a positive system adapted to `P` (every root of `Φ` that is not imaginary has positive real
part on the regular element of `P`). Then there is `B` with

`|z e^{−ρ_P(Y)} / w| ≤ B`

for all `(h, z)` in the ρ-cover of `H` for `Φ`, all `t`, `Y` with `t · exp Y = h`, and all `w`
with `(t, w)` in the ρ-cover of `T` for any finite set `S` of linear forms.

This is used for the Schwartz bounds of clause (a) of `InvariantIntegralRegularityStatement`
(Wallach 1988, 7.4.10, printed pp. 249–250).

## Auxiliary results

- `ParabolicPair.compactSpace_leviCartanSubgroup`: `T` is compact; it is isomorphic, as a
  topological group, to the compact part `H ∩ K` of `H` (`exists_zeroLeviCartanGroup_equiv`,
  `leviCartanGroupEquiv`, `isCompact_cartanCompactPart`).
- `ParabolicPair.coe_leviZeroToSlice_mem_maximalCompact`: the elements of `T`, viewed in `G`,
  lie in `K`.
- `ParabolicPair.norm_leviRhoCover_eq_one`: on the ρ-cover of `T`, `|w| = 1`, since
  `w² = ξ_{2ρ}(t)` and the root characters of the compact group `T` have absolute value `1`
  (`norm_cartanRootCharacter_eq_one`).

## Proof

By `norm_leviRhoCover_eq_one` it suffices to bound `|z| e^{−ρ_P(Y)}`. Write `h = (h · h_Y⁻¹) h_Y`
with `h_Y = exp Y` in `H`. Since `h · h_Y⁻¹ = t ∈ K`, the root characters at `h · h_Y⁻¹` are
bounded by a constant `B₁ ≥ 1` (`exists_bound_cartanRootCharacter_of_conj_mem` with the compact
set `K`), and `|ξ_β(h_Y)| = e^{β(Y)}` with `β(Y)` real (`cartanRootCharacter_eq_exp_of_coe_eq_exp`).
On the cover, `z² = ξ_{2ρ}(h) = ∏_{β ∈ Φ} ξ_β(h)`, so

`|z|² ≤ B₁^{|Φ|} e^{∑_{β ∈ Φ} β(Y)} = B₁^{|Φ|} e^{2ρ_P(Y)}`,

using `∑_{β ∈ Φ} β(Y) = 2ρ_P(Y)` for the adapted positive system (`sum_cartanRoot_splitToCartan`).
Hence `(|z| e^{−ρ_P(Y)})² ≤ B₁^{|Φ|}`, and since `B₁^{|Φ|} ≥ 1`, `|z| e^{−ρ_P(Y)} ≤ B₁^{|Φ|}`.
