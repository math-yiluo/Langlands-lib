# KP Theorem 8.5.2 at constant depth over the maximal unramified integers

Module `Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelProof`,
namespace `Langlands.Geometry.Building`.
All declarations are at an arbitrary universe `u`.

## Statement

`unramifiedMoyPrasadModel_of_blocks`: the propositions `MultipliableRootBlockModelStatement`
(block models of multipliable roots with their congruence subgroups) and
`MultipliableRootBlockDoubleStatement` (the model of `U_{2a,x,r}` is a closed subscheme of the
block model of a multipliable root `a`), both from module `MinimalCongruentFactorModels`,
imply `UnramifiedMoyPrasadModelStatement` (module `KPMoyPrasadUnramifiedModelStatements`):
Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Theorem 8.5.2 at the constant
concave function `r` over `𝒪 = fixedFieldIntegers F`.

`unramifiedMoyPrasadModel : UnramifiedMoyPrasadModelStatement`, the unconditional form: the
previous theorem applied to `multipliableRootBlockModel` (module `MultipliableRootBlockModels`)
and to `multipliableRootBlockDouble_of_existence multipliableRootBlockDoubleExistence` (modules
`MultipliableRootBlockDoubles` and `MultipliableRootBlockDoubleExistence`).

## Implemented proof

*The model.* `exists_minimalCongruentModel` (module `MinimalCongruentModelExistence`) gives a
smooth model `M` of `H` with geometrically connected fibres and `M(𝒪) = G(K)ᵐᶜ_{x,r}`.

*The factor models.* `exists_minimalCongruentDepthZeroCell` gives a torus/root model family
`A` over `{x}` whose ordered multiplication is an open immersion for every generic cocharacter
and every pair of enumerations of the indivisible roots negative and positive on it. The
factor groups and inclusions are `A.genericGroup o` and
`A.genericMap o`: for `o = none` the torus of a zero datum `E` whose inclusion represents the
centralizer of `S`, for `o = some a` a representative of the root subgroup of `a`. The factor
models `N o` are those of `TorusRootModelFamilyData.exists_minimalCongruentFactorModel`: smooth,
with geometrically connected fibres and integral points mapping onto the image of
`T(K)ᵐᶜ_r`, respectively onto the block `U_{a,x,r} U_{2a,x,r}`. Since these factor sets lie in
`G(K)ᵐᶜ_{x,r}` (`minimalCongruentFactorSet_subset`), smooth extension gives model homomorphisms
`φ o : N o → M` over the inclusions.

*Closed immersions.* The generic inclusions are closed immersions: the centralizer and the root
subgroups have closed representatives (`centralizer.isClosedSubgroup`,
`subgroup_has_smooth_closed_representative`), and every representative of a subgroup functor
with a closed representative is closed (`isClosedSubgroup_of_isClosedRepresentable`). For the
torus and the indivisible roots, `M(𝒪)` meets the factor groups in the factor sets:
`minimalCongruentMoyPrasad_comap_centralizer`, and for roots
`mem_filtration_zero_of_mem_minimalCongruentMoyPrasad` at depth zero and
`mem_filtrationBlock_of_mem_minimalCongruentMoyPrasad` at positive depth, with a generic `ν` or
`-ν` on which the root is positive (module `MinimalCongruentIntersections`). Fix one generic
cocharacter `ν₀` and enumerations of the indivisible roots negative and positive on it; the
ordered multiplication of the `φ` over the cell indices
is an open immersion (`TorusRootModelFamilyData.isOpenImmersion_minimalCongruentCell`), so
KP Lemma 8.5.5 in product form
(`IntegralModel.Hom.isClosedImmersion_of_isOpenImmersion_orderedMultiplication`) makes every
factor of the cell a closed immersion. The torus and every indivisible root occur in this cell
(`orderedIntegralIndex_natAdd_zero`, `orderedIntegralIndex_castAdd`,
`orderedIntegralIndex_natAdd_succ`, the sign of the pairing with `ν₀`). A root `b` that is not
indivisible is `2c` for a root `c` (`HasOppositeFactorPairs.eq_one_or_two_of_nsmul_mem`), which
is indivisible (`mem_indivisibleRoots_of_two_smul_mem`), and `4c` is not a root, so the factor
set of `b` is `U_{b,x,r}` (`minimalCongruentFactorSet_some_of_not_mem`). The root subgroup of
`b` lies in that of `c` (`double_subgroup_le`), giving `k : U_b → U_c` (`factorHom`), and
smooth extension gives `ψ : N (some b) → N (some c)` over `k`, since
`U_{b,x,r} ⊆ U_{c,x,r} U_{2c,x,r}`. `MultipliableRootBlockDoubleStatement` makes `ψ` a closed
immersion, and by generic rigidity (`IntegralModel.hom_eq_of_generic`)
`φ (some b) = ψ ≫ φ (some c)`, a composite of closed immersions.

*Unipotent subgroups.* `TorusRootModelFamilyData.exists_minimalCongruentUnipotentSubgroup`
(module `MinimalCongruentUnipotentSubgroup`) gives, for every generic `ν`, the smooth closed
subgroup scheme with unipotent fibres and the isomorphisms from the ordered products.

*Open cells.* For every generic `ν` and injective enumerations `aneg`, `apos` of the
indivisible roots negative and positive on `ν`, the ordered multiplication of the
`φ (orderedIntegralIndex aneg apos j)` is an open immersion by
`TorusRootModelFamilyData.isOpenImmersion_minimalCongruentCell`.
