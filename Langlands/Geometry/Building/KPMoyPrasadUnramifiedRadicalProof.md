# KP Corollary 8.5.13 at constant depth over the maximal unramified integers

Module `Langlands.Geometry.Building.KPMoyPrasadUnramifiedRadicalProof`,
namespace `Langlands.Geometry.Building`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`,
`H` an affine group over `K` with building data `B` whose centralizer `Z` of the maximal split
torus is a torus (`hT`), `x` a point of the apartment, and `G(K)ᵐᶜ_{x,r}` the group
`B.minimalCongruentMoyPrasad hT x r`. `MultipliableRootBlockModelStatement` (module
`MinimalCongruentFactorModels`) is the block-model input for multipliable roots; it is proved
by `multipliableRootBlockModel` (module `MultipliableRootBlockModels`).

## Statements

- `connectedSpace_specialFibre_of_minimalCongruent`: assuming
  `MultipliableRootBlockModelStatement`, for `r > 0` the special fibre of every smooth model
  `M` of `H` over `𝒪` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` is connected.
- `radicalPreimage_eq_minimalCongruentMoyPrasad_of_pos`: under the same assumption, for `r > 0`
  and every `i` representing the unipotent radical of the special fibre of such an `M`, every
  point of `M(𝒪)` reduces into the image of `i`: the radical preimage is
  `G(K)ᵐᶜ_{x,r}`.
- `unramifiedMoyPrasadRadicalPreimage_of_multipliableBlocks`:
  `MultipliableRootBlockModelStatement` implies `UnramifiedMoyPrasadRadicalPreimageStatement`
  (module `KPMoyPrasadUnramifiedModelStatements`), Kaletha–Prasad, *Bruhat–Tits theory: a new
  approach* (2023), Corollary 8.5.13 at the constant function `r`, in its corrected form: the
  radical preimage is `G(K)ᵐᶜ_{x,0+}` when `r = 0` and `G(K)ᵐᶜ_{x,r}` when `r > 0`.
- `unramifiedMoyPrasadRadicalPreimage : UnramifiedMoyPrasadRadicalPreimageStatement`, the
  unconditional form: the previous theorem applied to `multipliableRootBlockModel`.

## Implemented proof

*Connectedness.* As in the proof of `unramifiedMoyPrasadCongruence_of_multipliableBlocks`,
the depth-zero ordered open cell (`exists_minimalCongruentDepthZeroCell`, a generic
cocharacter `ν` and injective enumerations of the indivisible roots positive on `-ν` and on
`ν`) gives, by `TorusRootModelFamilyData.exists_minimalCongruentCell`, factor models of `M`,
smooth with geometrically connected fibres, whose ordered multiplication is an open immersion
into `M` and whose integral points have images the factor sets at depth `r`. For `r > 0`, every
element of `M(𝒪) = G(K)ᵐᶜ_{x,r}` is an ordered product of elements of these factor sets
(`minimalCongruentMoyPrasad_exists_orderedFactors`), and
`IntegralModel.connectedSpace_specialFibre_of_orderedCell` (module `OrderedCellConnectedFibre`)
gives connectedness. The residue field is algebraically closed and `𝒪` is Henselian
(`fixedFieldResidueIsAlgClosure`, `fixedFieldIntegers_strictHenselian`).

*Positive depth.* The special fibre `M_s` is smooth, connected (above) and unipotent
(`unramifiedMoyPrasadUnipotentFibre_of_multipliableBlocks`), and the identity of `M_s` is a
closed subgroup with normal range. The maximality field `greatest` of `IsUnipotentRadical i`
therefore puts every point of `M_s` in the range of `i`; in particular the rational points of
`U` map onto `M_s(κ)`, the radical preimage is all of `M(𝒪)`, and its image is
`M(𝒪) = G(K)ᵐᶜ_{x,r}`.

*Depth zero.* This case is `radicalPreimage_eq_minimalCongruentMoyPrasadPlus_zero` (module
`MinimalCongruentDepthZeroRadical`), which does not use the block models.
