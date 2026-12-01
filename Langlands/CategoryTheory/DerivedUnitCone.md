# The functorial cone of a derived unit followed by an exact functor

Module `Langlands.CategoryTheory.DerivedUnitCone`, namespace `Langlands.DerivedCone`.
Everything in the module is proved.

## Setting

Let `𝒜`, `𝒢`, `𝒮` be abelian categories with derived categories, `𝒜` and `𝒢` with K-injective
resolutions, and

- additive functors `i : 𝒜 ⥤ 𝒮`, `j : 𝒜 ⥤ 𝒢`, `r : 𝒢 ⥤ 𝒜` with an adjunction `adj : j ⊣ r`,
  where `j` preserves K-injective complexes (`Functor.PreservesKInjectiveComplexes`);
- functors `Li : D(𝒜) ⥤ D(𝒮)` and `Lj : D(𝒜) ⥤ D(𝒢)` with isomorphisms
  `αi : Qh ⋙ Li ≅ i ⋙ Qh` and `αj : Qh ⋙ Lj ≅ j ⋙ Qh` on the homotopy categories (the functors
  `Li`, `Lj` are computed levelwise, as for exact `i`, `j`);
- an adjunction `adj' : Lj ⊣ R(r)` with the total right derived functor of `r`, whose unit is
  compatible with the unit of `adj` on the homotopy category (hypothesis `hη`, the property of
  the unit of a derived adjunction stated in
  `Langlands.CategoryTheory.DerivedFunctorOnComplexes`).

The model is a scheme over a trait with the projection from its geometric generic fibre and the
inclusion of its special fibre: `j` and `r` are pullback and pushforward along the former, and `i`
is pullback along the latter.

- `whiskeredUnit i adj : i ⟶ (j ⋙ r) ⋙ i` is the unit of `adj` followed by `i`, with components
  `i (η_A) : i A ⟶ i (r (j A))`.
- `derivedSpecialization Li adj' : Li ⟶ Lj ⋙ R(r) ⋙ Li` is the unit of `adj'` followed by `Li`,
  with components `Li (η'_K)`.

## Result

- `unitFunctorialCone adj αi αj adj' hη : FunctorialCone (derivedSpecialization Li adj')`: the
  morphisms `Li K ⟶ Li (R(r) (Lj K))` have cones that are functorial in `K`
  (`Langlands.CategoryTheory.FunctorialCone`).

The cone is the third vertex of the derived cone triangle
`derivedConeTriangle (whiskeredUnit i adj)` of
`Langlands.CategoryTheory.DerivedConeTriangle`: on a K-injective complex `I` it is the image of
the mapping cone of the morphism of complexes `i I ⟶ i (r (j I))`.

## Proof

For a K-injective complex `I` the complex `j I` is K-injective, so:

- `pushPullKInjectiveIso αj I : R(r) (Lj (Q I)) ≅ Q (r (j I))`, from `objQIso` for `Lj` and
  weil-conjectures' `Functor.rightDerivedFunctorObjQIso` for `r` at `j I`;
- `nearbyKInjectiveIso αi αj I : Li (R(r) (Lj (Q I))) ≅ Q (i (r (j I)))`, applying `Li` and
  `objQIso` for `Li`.

Both are natural in `I` (`pushPullKInjectiveIso_hom_naturality`,
`nearbyKInjectiveIso_hom_naturality`), so `Lj ⋙ R(r) ⋙ Li` lifts the functor
`I ↦ Q (i (r (j I)))` on K-injective complexes (`nearbyKInjectivesIso`, `liftingNearby`), and `Li`
lifts `I ↦ Q (i I)` (`liftingExact`). The uniqueness of lifts along the localization of
K-injective complexes gives the identifications of the first two vertices,
`unitConeπ₁Iso adj αi : derivedConeTriangle (whiskeredUnit i adj) ⋙ π₁ ≅ Li` and
`unitConeπ₂Iso adj αi αj : … ⋙ π₂ ≅ Lj ⋙ R(r) ⋙ Li`, with components on `Q I` given by
`unitConeπ₁Iso_hom_app` and `unitConeπ₂Iso_hom_app`.

`derivedSpecialization_app_Q`: on a K-injective complex `I`, under these identifications, the
derived specialization is the image of the morphism of complexes `i I ⟶ i (r (j I))`. This is
`unit_app_Q` of `Langlands.CategoryTheory.DerivedFunctorOnComplexes` (the derived unit is the unit
on complexes) followed by the naturality of `objQIso` for `Li`.

`unitCone_mor₁`: hence the first morphism of the derived cone triangle corresponds to
`derivedSpecialization Li adj'`; it is checked on the objects `Q I`. The functorial cone is then
`FunctorialCone.ofTriangleFunctor` (`Langlands.CategoryTheory.FunctorialConeOfTriangle`).
