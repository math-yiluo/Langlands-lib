# A maximal compact with Iwasawa coverage and a prescribed infinite projection

Throughout, `G` is an affine group scheme over a number field `F`, and "maximal compact" refers to
`IsMaximalCompactSubgroup` for subgroups of `G(𝔸)` and to `IsMaximalCompact` for subgroups of the
infinite adelic points `G(𝔸_∞)`: a compact subgroup equal to every compact subgroup containing it.

- `IsMaximalCompactSubgroup.isMaximalCompact_map_infinite`: the image in `G(𝔸_∞)` of a maximal
  compact subgroup of `G(𝔸)` under the infinite projection is a maximal compact subgroup.
- `exists_iwasawaCompact_infinite_eq`: assume
  `FinitePlaceGroupPoints.ParabolicIwasawaStatement`. Let `G` be affine over `F` and connected
  reductive, `p₀ : P₀ → G` a closed immersion with `P₀` affine that is a parabolic subgroup, and
  `l₀ : M₀ → P₀` a rational Levi subgroup. For every maximal compact subgroup `K` of `G(𝔸)` there is
  a maximal compact subgroup `L` of `G(𝔸)` with Iwasawa coverage for `P₀`
  (`IsIwasawaCompact p₀ L`: `L` is compact and `P₀(𝔸) L = G(𝔸)`) and with the same image in
  `G(𝔸_∞)` as `K`.

The second statement asserts nothing about the intersections of `L` with Levi subgroups. J.
Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math.
Soc. 37 (2024), §2.1, p. 190, fix a maximal compact subgroup `K` of `G(𝔸)` in good position with
respect to `M_0` and record that then, for every standard parabolic subgroup `P = MU`,
`G(𝔸) = M(𝔸)U(𝔸)K` and `M(𝔸) ∩ K` is a maximal compact subgroup of `M(𝔸)`. The second statement
does not assert that `L` is in good position, and in particular does not assert the property of
`M(𝔸) ∩ L`.

## Proof

For the first statement, the image `K_∞` is compact as a continuous image. Let `L` be a compact
subgroup of `G(𝔸_∞)` containing `K_∞`, and let `K_f` be the image of `K` under the finite
projection. The preimage `B` of `L × K_f` under the splitting homeomorphism
`G(𝔸) ≃ G(𝔸_∞) × G(𝔸_f)` (`split`) is a compact subgroup of `G(𝔸)` containing `K`, hence equal to
`K` by maximality. For `y ∈ L` the point `pair y 1` lies in `B = K` and has infinite projection
`y`, so `y ∈ K_∞`.

For the second, `IntegralIwasawaFamily.existenceStatement_of_maximalCompact`, applied to
`IntegralModel.maximalCompactStatement`, gives an integral Iwasawa family at the finite places.
The Library theorem `AdelicSiegelFactors.exists_leviCompatible_parabolicIwasawaCompact` takes that
family, the existence at every infinite place of a Levi-compatible Iwasawa compact subgroup
(`InfinitePlaceGroupPoints.leviCompatibleIwasawaStatement`, for `P₀` and `l₀`) and the existence at
every finite place of a local Iwasawa compact subgroup (the hypothesis). It returns a family of
local subgroups whose coordinate subgroup `K₀` of `G(𝔸)` satisfies
`IsParabolicIwasawaCompact F G P₀ p₀ K₀`; hence `K₀` is maximal compact and has Iwasawa coverage
for `P₀` (`IsParabolicIwasawaCompact.isIwasawaCompact`). By the
first statement the infinite projections of `K₀` and of `K` are maximal compact, so by
`InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy` there is `s ∈ G(𝔸_∞)` with
`s (K₀)_∞ s⁻¹ = K_∞`. Let `L` be the conjugate of `K₀` by the image of `s` in `G(𝔸)`
(`ofInfinite`). It is maximal compact by `IsMaximalCompactSubgroup.map_conj`, has Iwasawa
coverage for `P₀` by `IsIwasawaCompact.conjInv`, and its infinite projection is
`s (K₀)_∞ s⁻¹ = K_∞` by `map_infinite_map_conj_ofInfinite`.
