# Tensor comparison for the cone of a whiskered unit

Let `𝒜`, `𝒢` and `𝒮` be Grothendieck abelian categories with closed braided
monoidal structures whose tensor products are additive in each variable and
which have functorial flat resolutions. Let `j : 𝒜 ⥤ 𝒢` and `r : 𝒢 ⥤ 𝒜` be
additive functors with an adjunction `adj : j ⊣ r`, and let `i : 𝒜 ⥤ 𝒮` be
an additive functor. The whiskered unit `i ⟶ (j ⋙ r) ⋙ i`
(`DerivedCone.whiskeredUnit i adj`) has a derived cone triangle `T`
(`DerivedCone.derivedConeTriangle`). For a functor
`Li : D(𝒜) ⥤ D(𝒮)` computed by `i` on complexes (an isomorphism
`αi : Qh ⋙ Li ≅ i.mapHomotopyCategory ⋙ Qh`), the module
`Langlands.CategoryTheory.DerivedUnitCone` identifies the first vertex of
`T` with `Li` (`DerivedCone.unitConeπ₁Iso`) and, given `Lj` computed by `j`
(with `αj`), the second vertex with `Lj ⋙ R(r) ⋙ Li`
(`DerivedCone.unitConeπ₂Iso`), where `R(r)` is the right derived functor of
`r`.

This module specializes the general comparison of
`Langlands.CategoryTheory.DerivedConeTensor` to this unit. It constructs the
morphism of triangles

`unitConeTensorHom : T(X) ⊗ Li(Y) ⟶ T(X ⊗ Y)`,

natural in `X` and `Y` in `D(𝒜)`, and computes its first two components
under the identifications above. When `i` is the pullback to the special
fibre and `j ⊣ r` the pullback and pushforward along the generic fibre, `T`
is the triangle of the specialization map whose cone is the vanishing cycles
complex (SGA 7 XIII (2.1.1)–(2.1.2); Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math.
IHÉS 65 (1987), (2.5.2)), and the two components are the comparisons of
`i^*` and of `i^* Rj_* j^*` with twists by a complex `Y`. This module is
generic and does not mention schemes.

## Hypotheses

The monoidal structures on complexes are instance parameters: `i` is lax
monoidal on complexes and `j` monoidal on complexes
(`[(i.mapHomologicalComplex (.up ℤ)).LaxMonoidal]`,
`[(j.mapHomologicalComplex (.up ℤ)).Monoidal]`). The results on components
also assume:

* `[Li.LaxMonoidal]`, and `hi`: for complexes `A` and `B`, the tensorator of
  `Li` at `(Q A, Q B)`, followed by `Li` of the tensorator of `Q` and the
  computation isomorphism `DerivedCone.objQIso i Li αi (A ⊗ B)`, agrees with
  the tensor product of the computation isomorphisms at `A` and `B`,
  followed by the tensorator of `Q` and `Q` of the tensorator of `i` on
  complexes. That is, `Li` is lax monoidal compatibly with the chain-level
  structure.
* For the second component, `[Lj.Monoidal]`, the same compatibility `hj` for
  `Lj` and `j`, `[j.PreservesKInjectiveComplexes]`, an adjunction
  `adj' : Lj ⊣ R(r)`, and `hε`: on the homotopy category, `Lj` of the
  derived unit of `r` followed by the counit of `adj'` is the computation
  isomorphism followed by the counit of `adj` on complexes. That is, the
  counit of `adj'` is the derived counit of `adj`.

## Chain level

* `unit_whiskerRight_projectionMorphism_map_μ`: for an adjunction `F ⊣ G` with
  `F` monoidal, the unit at `K` tensored with `P`, followed by the projection
  morphism `G (F K) ⊗ P ⟶ G (F K ⊗ F P)` and by `G` of the tensorator of
  `F`, is the unit at `K ⊗ P`. `map_projectionMorphism_comp_counit` and
  `map_projectionMorphism_map_μ_comp_counit` give the image of the
  projection morphism under `F` followed by the counit;
  `projectionMorphism_map_μ_natural_left` and `_right` give the naturality
  of the projection morphism followed by `G` of the tensorator.
* `unitChainB adj K P : i r j K ⊗ i P ⟶ i r j (K ⊗ P)` (all functors applied
  degreewise to complexes) is the tensorator of `i` followed by `i` of the
  projection morphism of `j ⊣ r` on complexes and of `r` of the tensorator of
  `j`. By `unit_whiskerRight_projectionMorphism_map_μ`, it is compatible with
  the unit (`unitChainB_comm`); it is natural in both variables
  (`unitChainB_natural_left`, `_right`).
* `unitChainTensorData adj` is the `ChainTensorData` of the whiskered unit
  whose maps are the tensorator of `i` on complexes and `unitChainB`.

## The comparison

`unitConeTensorHom adj αi` is `derivedConeTensorHom` of `unitChainTensorData
adj`, with `Λ = Li` and `e` the restriction to K-flat complexes of the
computation isomorphism `DerivedCone.objQNatIso i Li αi`. It is a natural
transformation from `sourceBifunctor` (`(X, Y) ↦ T(X) ⊗ Li(Y)`) to
`targetBifunctor` (`(X, Y) ↦ T(X ⊗ Y)`) of bifunctors
`D(𝒜) ⥤ D(𝒜) ⥤ Triangle (D(𝒮))`. Its components are morphisms of
triangles and so commute with the connecting maps.

## Components

* `unitConeTensorHom_hom₁`: for all `X Y : D(𝒜)`, the first component of
  `unitConeTensorHom` at `(X, Y)` followed by `unitConeπ₁Iso` at `X ⊗ Y` is
  `unitConeπ₁Iso` at `X` tensored with `Li Y`, followed by the tensorator
  `Li X ⊗ Li Y ⟶ Li (X ⊗ Y)`. It assumes `hi`.
* `unitConeTensorHom_hom₂`: for all `X Y : D(𝒜)`, the second component
  followed by `unitConeπ₂Iso` at `X ⊗ Y` is `unitConeπ₂Iso` at `X`
  tensored with `Li Y`, followed by the tensorator of `Li` at
  `(R(r) (Lj X), Y)` and `Li` of the projection morphism
  `R(r) (Lj X) ⊗ Y ⟶ R(r) (Lj X ⊗ Lj Y)` of `adj'` and of `R(r)` of the
  tensorator `Lj X ⊗ Lj Y ⟶ Lj (X ⊗ Y)`. It assumes `hi`, `hj` and `hε`.

The versions `unitConeTensorHom_hom₁_kInjective_kFlat` and
`unitConeTensorHom_hom₂_kInjective_kFlat` state the same identities at
`(Q I, Q P)` for a K-injective complex `I` and a K-flat complex `P`.

## Proof

* **On resolutions.** By `derivedConeTensorHom_app_app`, the component at
  `(Q I, Q P)` is the explicit composite `dChainApp`, whose first and second
  components are given by `dChainApp_hom₁` and `dChainApp_hom₂` (from the
  component lemmas `tensorMappingConeTriangleHom_hom₁/₂` of
  `Langlands.CategoryTheory.MappingConeTensorTriangle` through
  `chainConeTensorHom_hom₁/₂`). The factor `facApp` is rewritten with
  `DerivedCone.unitConeπ₁Iso_hom_app`, or with
  `DerivedCone.derivedConeTriangleUnit_app_of_isKInjective` and
  `DerivedCone.unitConeUnit_hom₂`, and the localized cone unit at `I ⊗ P`
  with `DerivedCone.unitConeUnit_hom₁` (the inverse computation
  isomorphism of `Li`) or `DerivedCone.unitConeUnit_hom₂` (the computation
  map `DerivedCone.nearbyUnitOnComplexes`). The first component then
  follows from `hi` (`hom₁_aux`); the second reduces (`hom₂_aux`) to
  `unitCone_core`.
* **`unitCone_core`.** For complexes `K` and `P`, `unitChainB adj K P`
  followed by `nearbyUnitOnComplexes` at `K ⊗ P` agrees with
  `nearbyUnitOnComplexes` at `K` tensored with `Li (Q P)`, followed by the
  tensorator of `Li`, `Li` of the projection morphism of `adj'` and the
  tensorators of `Lj` and `Q`. Using `hi` and the naturality of the
  computation isomorphisms of `Li` (`c2_aux`), it reduces to the identity
  `unitCone_star` in `D(𝒜)`.
* **`unitCone_star`.** For complexes `K` and `P`, the projection morphism of
  `j ⊣ r` on complexes and `r` of the tensorator of `j`, followed by the
  computation unit `Q (r B) ⟶ R(r) (Q B)` (`rightDerivedFunctorUnitQ`) at
  `B = j (K ⊗ P)`, agree with the computation unit at `j K` tensored with
  `Q P`, followed by the projection morphism of `adj'` and the tensorators
  of `Lj` and `Q`. Both sides are maps into `R(r)` of an object, so they are
  compared through their adjoint transposes under `adj'`. The transposes are
  computed with `counit_app_Q_unitQ`, the naturality of the counit,
  `map_projectionMorphism_map_μ_comp_counit` on complexes,
  `map_projectionMorphism_comp_counit` for `adj'`, `hj` in its tensorator and
  comonoidal forms (`δ_aux`), and the naturality of the comonoidal structure
  of `Lj` (`sideL_aux`, `sideR_aux`).
* **`counit_app_Q_unitQ`.** For every complex `B` in `𝒢`, `Lj` of the
  computation unit at `B` followed by the counit of `adj'` is the computation
  isomorphism of `Lj` at `r B` followed by `Q` of the counit of `adj` on
  complexes. For K-injective `B` this is `DerivedCone.counit_app_Q` (module
  `Langlands.CategoryTheory.DerivedCounitOnComplexes`, from `hε`). For a
  general `B`, it follows from a quasi-isomorphism `s : B ⟶ I` to a
  K-injective complex (`Q.map s` is an isomorphism, so it can be cancelled)
  and the naturality of the five maps involved (`counitQ_aux`). This lemma is
  stated for any additive adjunction `P ⊣ R` and any `LP` computed by `P`.
* **All objects.** `eq_of_naturality₂`: two families of morphisms between
  bifunctors that are natural in each variable agree if they agree on the
  images of two essentially surjective functors. It applies with
  `KInjectives.ι ⋙ Q` and `ιKFlat ⋙ Q`, both localization functors and so
  essentially surjective (`Localization.essSurj`). The naturality of the two
  sides comes from the naturality of `unitConeTensorHom`
  (`map_app_app_naturality_left/right`), of `unitConeπ₁Iso` and
  `unitConeπ₂Iso`, of the tensorators (`whiskerRight_μ_natural_left`,
  `whiskerLeft_μ_natural_right` and their variants with a further map), and
  of the projection morphism.
