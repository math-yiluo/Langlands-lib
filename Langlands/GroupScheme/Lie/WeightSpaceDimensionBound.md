# Lie dimension bounds from weight spaces of a split torus

Module `Langlands.GroupScheme.Lie.WeightSpaceDimensionBound`.

Let `k` be a field, `G` an affine group scheme locally of finite type over `k`, `T` a split
torus over `k` and `i : T → G` a homomorphism. The Lie algebra of `G` is the internal direct sum
of the weight spaces of `T` (`isInternal_weightSpace_of_isSplitTorus`); a root of `i` is a
nonzero character with nonzero weight space (`roots`).

- `finrank_weightSpace_zero_add_card_le_lieDimension`: for an injective family
  `χ : J → X^*(T)` of roots of `i`, indexed by a finite type `J`,
  `dim (weight space of 0) + |J| ≤ Lie.dimension G`. A nonzero vector from each weight space
  `χ j` gives a linearly independent family, since the weight spaces are independent
  (`iSupIndep.linearIndependent`); its span lies in the sum of the nonzero weight spaces, which
  meets the zero weight space trivially (`weightSpace_disjoint_iSup`).
- `lieDimension_torus_add_card_le_lieDimension`: if in addition `T` is affine and the
  underlying morphism of `i` is a monomorphism, then `Lie.dimension T + |J| ≤ Lie.dimension G`,
  because the tangent map of `i` embeds the Lie algebra of `T` into the zero weight space
  (`Lie.zeroWeightMap_injective`).

The second bound is the familiar inequality `dim G ≥ dim T + |Φ(G, T)|` for a torus in a
smooth group, stated with Lie dimensions; no smoothness or reductivity of `G` is assumed.
