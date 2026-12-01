# Reduction of the `Pic⁰` model theorem for semistable curves

The module `Langlands.AbelianScheme.SemistablePicardZeroModelReduction` states and proves that
the `Pic⁰` model theorem for semistable curves over a discrete valuation ring follows from the
existence of `Pic⁰_{X/V}` as an open subgroup of `Pic_{X/V}`. The proof also uses
representability of the Picard functor of a proper scheme over a field, which the Library
proves (`Langlands.AlgebraicGeometry.Picard.fieldPicardFunctorRepresentability`).

## `SemistablePicardZeroModelReductionStatement`

The proposition is the implication

`SemistablePicardZeroOpenSubgroupStatement.{u} → SemistablePicardZeroModelStatement.{u}`

between the following Library statements:

- `Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement`: for a semistable curve
  `x : X ⟶ Spec V` over a discrete valuation ring `V`, there are a commutative group scheme
  `G` over `V` and a morphism `φ` from its functor of points to `Pic_{X/V}` such that the
  structure morphism of `G` is smooth, separated, quasi-compact and geometrically connected,
  and `IsPicardOpenSubgroup x G.toGrp φ` holds: `φ` makes `G` an open subgroup of
  `Pic_{X/V}`.
- `Langlands.AbelianScheme.SemistablePicardZeroModelStatement`: for such `x` there is a
  commutative group scheme `G` over `V` with smooth, separated and quasi-compact structure
  morphism whose base change along every `t : Spec k ⟶ Spec V`, for a field `k`, is the
  identity component of the Picard scheme of the fibre `y : Y ⟶ Spec k` of `x`
  (`IsPicardIdentityComponent y`).

## Source and provenance

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page `p + 7`):

- §9.4, Theorem 1 (Deligne; printed p. 259): for a semi-stable curve `X → S`, `Pic⁰_{X/S}`
  is a smooth separated `S`-scheme, represented by an open subspace of `Pic_{X/S}`;
- §8.4, after Theorem 3 (printed p. 233): `Pic⁰_{X/S}` is defined fibrewise, as the elements
  of `Pic_{X/S}` whose restrictions to all fibres lie in the identity components of the
  Picard schemes of the fibres;
- §8.2, Theorem 3 (Murre, Oort; printed p. 211): the Picard functor of a proper scheme over a
  field is represented by a separated scheme locally of finite type.

The implication takes `SemistablePicardZeroOpenSubgroupStatement`, the open-subgroup form of
Theorem 9.4/1, and, with Theorem 8.2/3, deduces the fibrewise form in which
`SemistablePicardZeroModelStatement` is stated, following the fibrewise definition of
`Pic⁰_{X/S}` in §8.4. The connectedness of the fibres of `G` singles out the identity
component of each fibre.

## Proof as implemented

`semistablePicardZeroModelReduction` proves the proposition. Given the hypothesis and a
semistable curve `x : X ⟶ Spec V`, the open subgroup statement gives `G` and `φ`, and `G` is
the required group scheme: it is smooth, separated and quasi-compact. Let `k` be a field and
`h : IsPullback j y x t` a cartesian square with `t : Spec k ⟶ Spec V`.

1. `y` is proper, as the base change of the proper morphism `x`
   (`MorphismProperty.of_isPullback`). So `fieldPicardFunctorRepresentability`
   (`Langlands/AlgebraicGeometry/Picard/FieldPicardFunctorRepresentabilityProof.lean`) gives a
   scheme `Q` locally of finite type over `k` and a representation `e` of `Pic_{Y/k}` by `Q`.
2. `IsPicardOpenSubgroup.baseChange` (`Langlands/AbelianScheme/PicardOpenSubgroupBaseChange.lean`)
   shows that the base change `G_k` of `G` along `t` is an open subgroup of `Pic_{Y/k}`
   through `picardBaseChangeMap h G φ`.
3. `picardCommGroupScheme y e` is `Q` with the group law induced by the tensor product of
   invertible modules, and `e` satisfies `IsPicardMul` for it
   (`isPicardMul_picardCommGroupScheme`). `picardOpenSubgroupHom` gives a homomorphism of
   group schemes `G_k ⟶ Q`, an open immersion by `isOpenImmersion_picardOpenSubgroupMap`.
4. `G_k` is smooth and geometrically connected over `k`, because smoothness and geometric
   connectedness are stable under base change, and `Q` is locally of finite type. So
   `isRelativeIdentityComponent_of_isOpenImmersion` shows that `G_k ⟶ Q` is the relative
   identity component of `Q`. These are the data required by
   `IsPicardIdentityComponent y G_k`.
