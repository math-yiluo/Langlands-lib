# Open subgroups of the Picard functor: representation and base change

The module `Langlands/AbelianScheme/PicardOpenSubgroupBaseChange.lean` proves three facts about
open subgroups of the relative Picard functor (`Langlands.AbelianScheme.IsPicardOpenSubgroup`,
`Langlands/AbelianScheme/PicardOpenSubgroup.lean`):

1. If `Pic_{Y/S}` is represented by a scheme `Q`, an open subgroup `G` of `Pic_{Y/S}` gives a
   homomorphism of group schemes `G ⟶ Q` that is an open immersion.
2. Open subgroups of the Picard functor are stable under base change.
3. Over a field, the inclusion of a smooth, geometrically connected open subgroup into a group
   scheme locally of finite type is its relative identity component.

These are formal facts, used by `Langlands.AbelianScheme.semistablePicardZeroModelReduction`.

Notation: `picardFunctor f` is the fppf sheafification of `T ↦ Pic (X ×_S T)` and
`picardFunctorGrp f` is the same presheaf with its group law, the tensor product of invertible
modules. Both are in the WeilConjectures package, in
`WeilConjectures/AlgebraicGeometry/Picard/{Defs,Group}.lean`. A morphism `φ` from the functor
of points `schemeYoneda S` of `G` to `Pic_{X/S}` is an open subgroup when it is an open
immersion of presheaves and is a group homomorphism on `T`-points for every `T`.

## Identity components over a field

- `Langlands.GroupScheme.isRelativeIdentityComponent_id_of_geometricallyConnected`: a group scheme `G` whose structure morphism is
  geometrically connected is its own relative identity component
  (`Langlands.GroupScheme.IsRelativeIdentityComponent G (𝟙 G)`). The identity is an open
  immersion. Every residue fibre of `G` is connected, so its connected component of the unit
  is the whole fibre, and every `T`-point lies in the relative identity component.
- `isRelativeIdentityComponent_of_isOpenImmersion`: let `k` be a field and `j : P ⟶ G` a
  homomorphism of group schemes over `Spec k` that is an open immersion, with `G` locally
  of finite type and `P` smooth and geometrically connected. Then `j` is the relative
  identity component of `G`. Proof: `G` is smooth because it has the smooth open subgroup
  `P` (`Langlands.GroupScheme.smooth_of_smooth_open_subgroup`).
  `Langlands.GroupScheme.RelativeIdentityComponent.comp_open` then composes the identity
  component `𝟙 P` of `P` with the open subgroup inclusion `j` into the smooth group `G`.

## The group scheme representing the Picard functor

Fix `p : Y ⟶ S` and a representation `e : (picardFunctor p).obj.RepresentableBy Q`.

- `picardCommGroupScheme p e` is `Q` with the commutative group scheme structure transported
  from `picardFunctorGrp p` through `e`. It uses `GrpObj.ofRepresentableBySheafify` and
  `isCommMonObj_ofRepresentableBySheafify` from
  `WeilConjectures/CategoryTheory/Sites/SheafifyGrp.lean`; the latter is commutative
  because `Pic` is commutative. This is the structure in
  `AlgebraicGeometry.exists_commGrpObj_isPicardMul`, given here as a definition.
- `picardHomMulEquiv p e T`: `e.homEquiv` is a group isomorphism
  `(T ⟶ Q) ≃* (picardFunctorGrp p)(T)` (`homEquiv_mul_ofRepresentableBySheafify`).
- `isPicardMul_picardCommGroupScheme`: the representation `e` satisfies
  `AlgebraicGeometry.IsPicardMul` for this group structure (`homEquiv_symm_toSheafify_mul`).

Let `G` be a group scheme over `S` and `φ : schemeYoneda S G ⟶ Pic_{Y/S}`.

- `picardOpenSubgroupMap p e φ : G.X ⟶ Q` is the morphism classifying the element
  `φ(𝟙_G) ∈ Pic_{Y/S}(G)` under `e`. By `homEquiv_comp_picardOpenSubgroupMap`, the point
  `a ≫ picardOpenSubgroupMap p e φ` corresponds under `e` to `φ(a)`, for every `T`-point
  `a` of `G`. This follows from naturality of `e.homEquiv` and of `φ`.
- If `IsPicardOpenSubgroup p G φ`, then `picardOpenSubgroupMap_mul` and
  `picardOpenSubgroupMap_one` show that composition with the classifying map is
  multiplicative and unital on `T`-points. The proof applies the injective map
  `picardHomMulEquiv p e T` and uses the group homomorphism `h` agreeing with `φ` that
  `IsPicardOpenSubgroup` provides. `isMonHom_picardOpenSubgroupMap` specializes these
  facts to the projections `G.X ⊗ G.X ⟶ G.X` and to the unit, which gives `IsMonHom`.
- `isOpenImmersion_picardOpenSubgroupMap`: the classifying map is an open immersion of
  schemes. The square formed by `φ`, the Yoneda image of the classifying map and the
  isomorphism `uliftYoneda Q ≅ Pic_{Y/S}` induced by `e` commutes, and it is a pullback
  because its horizontal arrows are isomorphisms. So
  `Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion.projection`, applied to the
  open immersion `φ`, shows that the represented projection is an open immersion.
- `picardOpenSubgroupHom` is the classifying map as a morphism of group schemes
  `G ⟶ (picardCommGroupScheme p e).toGrp` (`Grp.homMk`).

## Base change

Fix a cartesian square `h : IsPullback j y x t` with `x : X ⟶ S`, `t : S' ⟶ S`,
`y : Y ⟶ S'` and `j : Y ⟶ X`. Write `ψ` for the base change isomorphism
`AlgebraicGeometry.picardFunctorIsoOfIsPullback h` from `Pic_{X/S}` restricted along
`Over.map t` to `Pic_{Y/S'}`. On classes of invertible modules, `ψ` is pullback along the
identification `Y ×_{S'} T ≅ X ×_S T` (`AlgebraicGeometry.pullbackIsoOfIsPullback`); this
is `AlgebraicGeometry.picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor`.

- `mapPullbackAdjMulEquiv t G U`: for a group scheme `G` over `S` and `U` over `S'`, the
  adjunction bijection of `Over.map t ⊣ Over.pullback t` between `U`-points of the base
  change of `G` and `U`-points of `G` is a group isomorphism. The multiplicativity is
  `Langlands.GroupScheme.mapPullbackAdj_homEquiv_mul`.
- `picardFunctorIsoOfIsPullback_hom_naturality` restates the naturality of `ψ` on sections.
- `toPicardFunctor_pic_map_inv_eq`: let `g : Z ⟶ T` be a morphism over `S'` and
  `v ∈ Pic_{X/S}(T)`. If the class of an invertible module `a` on `Y ×_{S'} Z` equals
  `g^* ψ(v)`, then the class of the corresponding module on `X ×_S Z` equals `g^* v`. The
  proof applies the injective map `ψ_Z`, then the description of `ψ` on classes, naturality
  of `ψ` and the hypothesis.
- `picardFunctorBaseChangeHom h T`: `ψ_T` is a group homomorphism
  `(picardFunctorGrp x)(T) →* (picardFunctorGrp y)(T)`. Proof: the group law of a sheafified
  presheaf of groups is glued from the presheaf's group law. Equality of two sections of
  `Pic_{Y/S'}(T)` can be checked after pulling back along morphisms `g : Z ⟶ T` on which
  `ψ(s)` and `ψ(s')` come from classes `a`, `b` of invertible modules
  (`CategoryTheory.SheafifyGrp.ext_of_imageSieve`). There, `g^*(ψ(s) ψ(s'))` is the class
  of `a ⊗ b` (`CategoryTheory.map_sheafify_mul`). By naturality,
  `g^* ψ(s s') = ψ_Z(g^*(s s'))`. By `toPicardFunctor_pic_map_inv_eq`, `g^* s` and
  `g^* s'` are the classes of the modules corresponding to `a` and `b` on `X ×_S Z`, so
  `g^*(s s')` is the class of their tensor product. Pullback along the identification of
  fibre products is multiplicative (`AlgebraicGeometry.Scheme.Pic.map_mul`), so `ψ_Z` of
  this class is the class of `a ⊗ b`.
- `picardBaseChangeMap h G φ` is the base change of `φ : schemeYoneda S G ⟶ Pic_{X/S}`. It
  is the composite of the identification of the functor of points of the base change of `G`
  with the restriction of the functor of points of `G`
  (`Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYonedaBaseChangeIso`), the restriction
  of `φ` along `Over.map t` (`restrictPresheaf t`), and `ψ`.
- `IsPicardOpenSubgroup.baseChange`: if `IsPicardOpenSubgroup x G φ`, then
  `IsPicardOpenSubgroup y (G base-changed along t) (picardBaseChangeMap h G φ)`. The
  restriction of the open immersion `φ` is an open immersion
  (`Langlands.AlgebraicGeometry.AlgebraicSpace.relative_restrictPresheaf_map`). Composing
  with isomorphisms preserves this, because open immersions of schemes respect
  isomorphisms (`MorphismProperty.RespectsIso.precomp`, `.postcomp`). On `T`-points, the
  base-changed map is the composite of three homomorphisms: the inverse of
  `mapPullbackAdjMulEquiv t G T`, the homomorphism on `(Over.map t)(T)`-points given by
  the hypothesis, and `picardFunctorBaseChangeHom h T`.

## Sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page `p + 7`):
§8.1 (printed pp. 201–202), where the relative Picard functor is the fppf sheafification of
`T ↦ Pic (X ×_S T)`; §8.4, after Theorem 3 (printed p. 233), where `Pic⁰_{X/S}` is defined
fibrewise and represented by an open subspace of `Pic_{X/S}`. The book uses the statements of
this module without proof; the proofs above are written for the Library's definitions.
