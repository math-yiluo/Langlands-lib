# The central coordinates of a point of `G(𝔸)` and its height

Module `Langlands.Global.AdelicSplitCentreHeightCoordinates`, namespace
`Langlands.Global.ArthurTruncation`.

## Purpose

Lapid (*On Arthur's asymptotic inner product formula of truncated Eisenstein series*, 2011, §2,
p.311) decomposes `H_0(g) ∈ 𝔞_0` as `H_0^G(g) + H_G(g)` with `H_G(g) ∈ 𝔞_G`, and
`G(𝔸) = G(𝔸)¹ × A_G`. In the Library the second decomposition is written with coordinates: for a
split component `a : A → G` of `G` that factors through the maximal split torus `T` and a basis
`b_1, …, b_m` of `𝔞_G` (`relativeCentralDirections`), the module
`Langlands.Global.AdelicSplitCentreLebesgueCoordinates` defines the central point
`z(y) ∈ G(𝔸)` with coordinates `y ∈ ℝ^m` (`SplitCentreCoordinates.centralPoint`) and the central
coordinates `Y(g) ∈ ℝ^m` of `g ∈ G(𝔸)` (`SplitCentreCoordinates.centralCoordinate`), so that
`g = n z(Y(g))` with `n ∈ G(𝔸)¹`. This module relates these coordinates to the height `H_0` of
Arthur's truncation (`height`), defined through the Iwasawa decomposition for the minimal
parabolic subgroup.

## Rational characters of `G` and the height

* `pair_restrict_height`: for a rational character `χ` of `G`,
  `⟨χ|_T, H_0(g)⟩ = log |χ(g)|` (`characterLog`). Proof: write `g = q k` with `q` in the
  minimal parabolic subgroup and `k ∈ K`; `log |χ|` vanishes on the compact subgroup `K`
  (`characterLog_eq_zero_on_compactSubgroup`), and the height pairs with the restriction of `χ`
  to the minimal parabolic subgroup (`Idempotence.height_pair_character`).
* `pair_restrict_levelProjection`: `⟨χ|_T, H_G⟩ = ⟨χ|_T, H⟩` for `H ∈ 𝔞_0` and its projection
  `H_G` to `𝔞_G` (`ArthurRelative.levelProjection` for `Δ_0`); this is
  `toCharacterDual_levelProjection` for the parabolic subgroup `G`.

## Central points

* `height_centralPoint_mul`: `H_0(z(y) g) = ∑_r y_r b_r + H_0(g)`, and `height_centralPoint`:
  `H_0(z(y)) = ∑_r y_r b_r`. Proof: `z(y)` is the image of a point of `T(𝔸)` whose logarithm is
  the functional of `∑_r y_r b_r` (`SplitCentreCoordinates.chart_log`), and the height is
  additive for torus points (`height_torus_mul`, `height_torus_eq`).
* `centralPoint_mem_canonicalSubgroup`: the central points lie in the split centre of `G(𝔸)`
  (`RestrictionSplitCentre.canonicalSubgroup`), the image of the positive points of any split
  component.

## The projection of the height to `𝔞_G`

Assume that the restriction of rational characters of `G` to `A` is injective with image of
finite index, so that the central coordinates are defined.

* `eq_zero_of_forall_pair_restrict_eq_zero`: a vector `w ∈ 𝔞_G` with `⟨χ|_T, w⟩ = 0` for all
  rational characters `χ` of `G` is zero. Proof: `w = ∑_r y_r b_r`; the central point `z(y)` has
  the same character logarithms as `z(0)`, so `y = 0` by the uniqueness of the central
  coordinates (`SplitCentreCoordinates.centralCoordinate_eq_of_characterLog`).
* `levelProjection_height_eq_sum_centralCoordinate`: the projection of `H_0(g)` to `𝔞_G` is
  `∑_r Y(g)_r b_r`. Proof: for `g = n z(y)` with `n ∈ G(𝔸)¹`,
  `H_0(g) = ∑_r y_r b_r + H_0(n)`; the projection of `H_0(n)` to `𝔞_G` pairs to
  `log |χ(n)| = 0` with every `χ` and is zero by the preceding statement.
* `centralCoordinate_eq_of_height_eq`: two points with the same height have the same central
  coordinates, because the `b_r` are linearly independent.
