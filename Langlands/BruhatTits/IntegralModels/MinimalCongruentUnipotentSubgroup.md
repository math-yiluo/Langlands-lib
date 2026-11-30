# The unipotent subgroup schemes of a model of `G(K)ᵐᶜ_{x,r}`

Module `Langlands.BruhatTits.IntegralModels.MinimalCongruentUnipotentSubgroup`,
namespace `Langlands.BruhatTits.IntegralModels`.
All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F`, `𝒪 = fixedFieldIntegers F`,
`H` an affine group over `K` with building data `B` whose centralizer `Z` of the maximal split
torus `S` is a torus (`hT`), `x` a point of the apartment, `G(K)ᵐᶜ_{x,r}` the group
`B.minimalCongruentMoyPrasad hT x r`, and `A` a torus/root model family over `{x}` for a zero
datum `E` whose torus inclusion represents the centralizer (`hrep`), with factor groups
`A.genericGroup o` and inclusions `A.genericMap o` for `o = none` (the torus) and `o = some a`
(the root group of `a`). For a cocharacter `ν`, `positiveRelativeRoots B.i ν` are the roots
positive on `ν` and `U(ν)` is the subgroup `Dynamic.unipotent` of the cocharacter `ν` of `H`.

## Statements

- `isClosedRootSet_positiveRelativeRoots`: the roots positive on `ν` form a closed set of roots.
- `mem_rootFiltrationSpan_of_mem_minimalCongruentMoyPrasad`: for a generic cocharacter `ν` and
  every `r ≥ 0`, an element of `G(K)ᵐᶜ_{x,r}` in the span of the root groups of the roots
  positive on `ν` lies in the span of their depth-`r` filtrations `U_{b,x,r}`.
- `TorusRootModelFamilyData.exists_minimalCongruentUnipotentSubgroup`: assume that `N₀` has
  integral points `G(K)ᵐᶜ_{x,0}` and that the ordered multiplication of `A` is an open immersion
  for every generic cocharacter and all injective enumerations of the indivisible roots negative
  and positive on it. Let `M` be a smooth model of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}`, `N o` smooth
  models of the factor groups whose integral points map onto the factor sets at depth `r`, and
  `φ o : N o → M` model homomorphisms over the `A.genericMap o`. Then for every generic
  cocharacter `ν` there are a smooth group scheme `V` over `𝒪` with unipotent generic and
  special fibres and a closed subgroup inclusion `j : V → M` such that, for every injective
  enumeration `a` of the indivisible roots positive on `ν`, there is an isomorphism
  `e : ∏_k N (some (a k)) ≅ V` of schemes over `𝒪` with `e ≫ j` the ordered multiplication of
  the `φ (some (a k))`. This is the unipotent-subgroup clause of Kaletha–Prasad, *Bruhat–Tits
  theory: a new approach* (2023), Theorem 8.5.2, at the constant function `r`.

## Implemented proof

`isClosedRootSet_positiveRelativeRoots` is linearity of the pairing with `ν`.

For `mem_rootFiltrationSpan_of_mem_minimalCongruentMoyPrasad`: at depth zero
`G(K)ᵐᶜ_{x,0} = G(K)_{x,0}` (`minimalCongruentMoyPrasad_zero`) and the root-intersection clause
of `MaximalUnramified.localMoyPrasadGroupProperties`, for the closed set of positive roots and
the real cocharacter `1 ⊗ ν` (`RealTorusSpace.eval_tmul`), gives the claim. At positive depth,
the decomposition `g = n · j(t) · q` of `minimalCongruentMoyPrasad_eq_negative_image_positive`,
compared with `g = 1 · 1 · g` by `eq_of_mul_eq_mul`, gives `g = q`.

For the main statement, `V` is the schematic closure `closureModel M jU` of a closed
representative `jU : U → H` of `U(ν)`, supplied with a decomposition `∏ U_{a₀ k} ≅ U` for one
enumeration `a₀` of the indivisible roots positive on `ν` by
`RelativeRoot.dynamicRootOrderedProduct`; `j` is its inclusion `closureModelHom M jU`, a closed
subgroup (`closureModelHom_isSchematicClosure`).

- *Points of `U`.* Every rational point of `U` is an ordered product of points of the root
  groups `U_{a₀ k}` (`comp_orderedMultiplication`), so it lies in the span of the positive root
  groups.
- *Each ordering.* For an injective enumeration `a` of the indivisible roots positive on `ν`,
  `dynamicRootOrderedProduct` gives another representative of `U(ν)` with a decomposition
  along `a`; transporting it along the
  comparison isomorphisms of representatives of `U(ν)` and of the root subgroups
  (`isoOfIsRepresentedBy`, `orderedMultiplication_map`) gives an isomorphism
  `∏_k A.genericGroup (some (a k)) ≅ U` compatible with the ordered multiplication of the
  inclusions. The ordered multiplication of the `φ (some (a k))` is an immersion: it is the
  restriction (`isImmersion_orderedMultiplication_tail`, `orderedIntegralIndex_natAdd_succ`) of
  the ordered open cell of `M` for an enumeration `aneg` of the indivisible roots positive on
  `-ν`, followed by the torus and by `a`, which is an open immersion by
  `TorusRootModelFamilyData.isOpenImmersion_minimalCongruentCell`, applied with `hN₀pts` and
  with the depth-zero cell hypothesis `hA` for `aneg` and `a`.
  An integral point of `M` in `U(K)` lies in `G(K)ᵐᶜ_{x,r}` and in the span of the positive
  root groups, hence in the span of the `U_{b,x,r}`, hence
  (`exists_orderedBlocks_of_mem_rootFiltrationSpan`) it is an ordered product of elements of the
  blocks of the `a k`, which are generic points of integral points of the `N (some (a k))`.
  `IntegralModel.smooth_closureModel_and_exists_orderedMultiplication_iso` then gives
  smoothness of `V` and the isomorphism `e`.
- *Unipotent fibres.* The generic fibre is `U`, unipotent
  (`IntegralModel.isUnipotent_closureModel_genericFibre`). The special fibre is unipotent by
  `IntegralModel.isUnipotent_specialFibre_closureModel` for the cocharacter `ν` of `H`, whose
  hypothesis that conjugation by `ν(t)`, `t ∈ 𝒪ˣ`, preserves `M(𝒪) = G(K)ᵐᶜ_{x,r}` is
  `cocharacter_conj_mem_minimalCongruentMoyPrasad` (module `MinimalCongruentIntersections`).
