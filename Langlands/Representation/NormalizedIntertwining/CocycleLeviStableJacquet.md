# Jacquet integrals stabilized relative to a Levi action are values of the extended functional

This module repeats the argument of `CocycleStableJacquet` for Jacquet integrals
stabilized relative to a group action (`HasActionStableIntegral`, module
`HarmonicAnalysis/ActionStableIntegral`). There the truncations are only required to be
stable under a compact open subgroup of an acting group `G`. The group `G` is abstract and
acts on the radical `Matrix (Fin (n + 1)) (Fin (m + 1)) F`. The hypotheses are:

- any two compact subgroups of `G` are contained in a common compact open subgroup
  (`CompactOpenDirected`), and `G` has a compact open subgroup;
- every compact open additive subgroup of the radical lies in a stable one
  (`HasStableHulls`);
- `ContainsUnipotentConjugations`: every rectangular conjugation `x ↦ u₂⁻¹ x u₁` by upper
  unipotent blocks `u₁`, `u₂` is the action of an element of `G`.

## Results

- `actionJacquet_rightTranslate_intertwiningUnipotent`: right translation by an element
  `n(y)` of the radical multiplies the stable value by the radical character.
- `actionJacquet_exchangedDiagonal`: the exchanged unipotent diagonal blocks act by the
  scalar of a left-covariance law of the inducing function. The conjugation is the action
  of an element `g₀` of `G`, so `HasActionStableIntegral.comp_smul` applies.
- `twoBlockActionJacquet_rightTranslate`: the stable two-block Jacquet integral of
  `pairFunctional ℓ₁ ℓ₂` transforms by the standard character under every upper
  unipotent right translation.
- `actionJacquet_eq_of_cell`: under the hypotheses of `hasJacquetIntegral_eq_of_cell`
  (module `CocycleStableJacquet`), every Jacquet integral stabilized relative to `G` is
  the value of the Whittaker functional `J` that agrees with the Jacquet integral on cell
  vectors.

## Proof of the last result

The relation "the integral of `f` stabilizes to `w` relative to `G`" is single-valued
(`unique_of_hulls`), additive (`add_of_directed`), homogeneous and covariant. On cell
vectors it holds with the value of `J`, because an ordinary stabilized integral is stable
relative to `G` (`HasStableIntegral.hasActionStableIntegral`). Then
`eq_of_characterAverage_value` (module `Jacquet/CharacterAverageValue`) concludes.

The module `CocycleLeviJacquetValue` takes for `G` the Levi action of
`Shahidi/LeviJacquetIntegral`.
