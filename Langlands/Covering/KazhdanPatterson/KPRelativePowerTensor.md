# Central products of the relative determinant-power groups

Let `B` be a block shape of `r` with a refinement `S`, `κ i` central 2-cocycles on
the blocks, twisted by `H` and `c` to the block cocycles
`twistedBlockCocycle B κ H c i`, and `m` a comparison of the block Levi cocycle with
an ambient cocycle `σ` on `GL_r(F)`. When every coefficient satisfies `a ^ e = 1`
(hypothesis `hexp`) and the coarse shape has at least one block
(`hB : 0 < B.length`), the Library's
`localAmbientPowerPresentation B e κ H c σ m hexp hB` presents the covered
blockwise determinant-power subgroup `powerLeviPreimage B e σ` as a central
product of the covered power subgroups `powerFactorPreimage B e κ H c i` of the
blocks. This module restricts that presentation to the fine Levi of the
refinement.

In Kaplan, Lapid, and Zou, Section 4.2, p. 1065, the cover of
`H_{γ,β} = G_γ ∩ H_β` appears in two ways, inside the cover of `G_β` and as a
product over the blocks, related by a natural isomorphism `ι_{γ,β}`. The central
product below realizes the second description inside the first.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `relativeFactorLevi B S e κ H c i` is the intersection of the covered fine Levi
  `leviPreimage (S i) (twistedBlockCocycle B κ H c i)` with the covered power
  subgroup `powerFactorPreimage B e κ H c i`, viewed inside the latter
  (`Subgroup.subgroupOf`).
- `relativeAmbientLevi B S e σ` is the intersection of the covered fine Levi
  `leviPreimage (B.flatten S) σ` with `powerLeviPreimage B e σ`, viewed inside the
  latter; this is the covered `H_{γ,β}`.
- `mem_relativeAmbientLevi_projection_iff`: the projection of a tuple `x` of
  covered block elements lies in `relativeAmbientLevi` exactly when every `x i`
  lies in `relativeFactorLevi`. The linear image of the projection is the coarse
  Levi embedding of the tuple of block projections, and
  `refinedLevi_map_leviEmbedding` identifies the fine Levi with the image of the
  tuples whose blocks lie in the inner Levis; injectivity of the coarse Levi
  embedding gives the converse.
- `image_relativeFactorLevi`: hence the image of the product of the
  `relativeFactorLevi` is `relativeAmbientLevi`.
- `powerFactorCoefficientInclusion_range_le`: each `relativeFactorLevi` contains
  the coefficients of its block.
- `relativeBlockPowerCentralProductPresentation` is the restricted central product
  presentation, `CentralProductPresentation.restrict` applied to these data.
- `centralProductTensorAction_comp_relative`: for representations `ρ i` of the
  covered power blocks on which the coefficients act by the faithful character `ε`,
  restricting the descended tensor action `centralProductTensorAction` of the
  ambient presentation to `relativeAmbientLevi` gives the descended tensor action
  of the restricted presentation on the restricted `ρ i`. Both sides evaluate the
  same external tensor action on a lift of a relative element to a tuple of block
  elements (`centralProductTensorAction_projection`).
