# Determinant powers for a refined covered Levi

Let `B` be a block shape of `r`, `S : BlockRefinement B` a refinement of each of its
blocks, and `e` a natural number. This module compares three subgroups of
`GL_r(F)` and of a central extension `σ.Extension` of it: the Levi of the flattened
shape `B.flatten S`, the blockwise determinant-power subgroup of the coarse Levi
(`blockPowerEmbedding B e`, matrices whose coarse diagonal blocks have
determinant in `(F^×)^e`), and their intersection.

In Kaplan, Lapid, and Zou, Section 4.2, p. 1064, `H_β` is the subgroup of the Levi
`G_β` whose blocks have determinant congruent to one modulo `n`-th powers, and on
p. 1065 they set `H_{γ,β} = G_γ ∩ H_β` for a refinement `γ ≺ β`, together with its
preimage in the cover. Here `e` plays the role of `n`, `B` that of `β` and
`B.flatten S` that of `γ`. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `RelativeBlockPowerLevi B S e` is the product over the coarse blocks `i` of the
  elements of the `i`-th inner Levi `(S i).Levi F` whose image under
  `(S i).leviEmbedding F` has determinant an `e`-th power.
- `relativeBlockPowerInclusion B S e` sends such a tuple to the blockwise
  determinant-power Levi `BlockPowerLevi B e F` by the inner Levi embeddings.
- `range_relativeBlockPowerEmbedding`: the image of `RelativeBlockPowerLevi` in
  `GL_r(F)` is `(B.flatten S).leviSubgroup F ⊓ (blockPowerEmbedding B e).range`,
  the linear group `H_{γ,β}`. The proof passes between fine and nested
  coordinates with `flattenedLeviProductEquiv` and uses injectivity of the coarse
  Levi embedding.
- `range_blockPowerEmbedding_flatten_le`: the blockwise determinant-power subgroup
  of the fine Levi lies in this intersection. The determinant of a coarse block is
  the product of the determinants of its fine blocks (`determinant_leviEmbedding_eq_prod`),
  and simultaneous reindexing preserves determinants.
- `relativeBlockPowerPreimage_eq`: the preimage of the image of
  `RelativeBlockPowerLevi` under `projection σ` is
  `leviPreimage (B.flatten S) σ ⊓ powerLeviPreimage B e σ`, the covered `H_{γ,β}`.
- `powerLeviPreimage_flatten_le`: `powerLeviPreimage (B.flatten S) e σ` lies in that
  intersection.
- `leviPreimage_factor_refined_power`: every `x` in the covered coarse Levi
  `leviPreimage B σ` is a product `y * z` with `y` in the covered fine Levi
  `leviPreimage (B.flatten S) σ` and `z` in `powerLeviPreimage B e σ`.

## Proof of the factorization

Write the projection of `x` as a tuple `m` of coarse blocks. In each coarse block
take the diagonal matrix `d i` whose first entry is `det (m i)` and whose other
entries are one. It lies in every Levi of a refinement of that block, in particular
in `(S i).leviSubgroup F`, and has the same determinant as `m i`. Lift the coarse
Levi element `d` through the surjective cover projection to `y`. The flattened Levi
equivalence shows that `y` lies in the covered fine Levi, and `y⁻¹ * x` projects to
the tuple `(d i)⁻¹ * m i`, whose blocks have determinant one, hence lies in the
covered power subgroup.
