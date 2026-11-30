# The two-block section is induced from the exact Whittaker models

Module `Langlands.Global.Factors.RealTwoBlockJacquetSlices`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. Its main result is `isInducedSection_twoBlockSection`. Let `d₁`, `d₂` be real block lists
of ranks `r + 1`, `t + 1` with `expand dᵢ = characterList pᵢ zᵢ`, and let `φ` be a compact profile on
`O(r+t+2)` of parity `blockCat p₁ p₂`. Suppose the standard section `standardSection z φ` satisfies,
for some exponent vector `z`, the Fourier vanishing conditions of the induction blocks of `d₁ ++ d₂`
(the conditions defining `realStandardModule`). Then `twoBlockSection (-a) p₁ p₂ z₁ z₂ φ` satisfies
`IsInducedSection ℝ r t W` for `W` the Levi product span of `realWhittakerModel r d₁ a` and
`realWhittakerModel t d₂ a`.

## Fourier conditions on the slices

- `leviEmbedding_rotation_left`, `leviEmbedding_rotation_right`: the rotation
  `RealBlockRotation.blockRotation` in coordinates `p, p+1` of one block, embedded in the Levi, is the
  rotation of `GL_(r+t+2)` in the corresponding coordinates.
- `standardSection_unitary`, `rotU`, `toUnits_rotU`, `toUnits_compactLevi_mk`: bookkeeping between
  orthogonal matrices and units.
- `standardSection_left_mem`, `standardSection_right_mem`: under the hypothesis above, the standard
  sections of the first slices `κ₁ ↦ φ(diag(κ₁, κ₂) k)` at `z₁` lie in
  `Automorphic.realStandardKFinite (r + 1) d₁`, and those of the second slices at `z₂` lie in the
  module of `d₂`. The Fourier conditions are integrals over the rotations of a block, and they only
  involve values on the orthogonal group (`InductionStages.mem_realStandardModule_of_unitaryCompact`).
  On the orthogonal group the slice is `φ` composed with `diag`, and the rotation of a block is a
  rotation of `GL_(r+t+2)` (`RealLeviSlices.realInducedBlockAt_append_left/right` locate the blocks).

## Membership of the slices

- `standardSectionLinear`: standard sections as a linear map of profiles.
- `blockMap_mem_realWhittakerModel`: if the standard section of a profile lies in the compact-finite
  standard module of `d`, its block coefficient for `-a` lies in `realWhittakerModel n d a`. This is
  `RealPrincipalSeries.realWhittakerModel_eq_range_descendingCanonical`, which identifies the exact
  model with the range of the canonical map on the standard submodule.
- `leviMap_mem_leviProductSpan`: every normalized slice of the section, a Levi coefficient
  `leviMap (-a) p₁ p₂ z₁ z₂ (profileSlice φ k)`, lies in `W` (`leviMap_mem_span`).

## The induced section

`isInducedSection_twoBlockSection` assembles four facts. Smoothness is `contMDiff_twoBlockSection`.
Unipotent invariance is `twoBlockSection_unipotent_mul`. The normalized slices are described by
`normalizedSlice_twoBlockSection` and lie in `W` by `leviMap_mem_leviProductSpan`. Finite orthogonal
type is `finiteDimensional_twoBlockSection`.

The content is internal to the formalization of the local two-block Jacquet integral.
