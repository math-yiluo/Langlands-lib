# Derived cone triangles and tensor products

Let `C` and `D` be Grothendieck abelian categories with closed braided
monoidal structures whose tensor products are additive in each variable and
which have functorial flat resolutions (the hypotheses under which the
weil-conjectures package builds the derived tensor product). Let
`τ : F ⟶ G` be a natural transformation of additive functors `C ⥤ D`, and
let `T = DerivedCone.derivedConeTriangle τ` be its derived cone triangle:
the functor `D(C) ⥤ Triangle (D(D))` sending `Q I`, for a K-injective
complex `I`, to the image of the mapping cone triangle of
`τ_I : F I ⟶ G I` (module `Langlands.CategoryTheory.DerivedConeTriangle`).

This module constructs, from chain-level compatibilities of `F`, `G` and `τ`
with the tensor product, a morphism of triangles

`T(K) ⊗ Λ(X) ⟶ T(K ⊗ X)`

natural in the two objects `K` and `X` of `D(C)`, where `Λ : D(C) ⥤ D(D)` is
a functor computed by `F` on K-flat complexes. It is the general form of the
comparison by which a cone of a morphism of derived functors (for instance
the vanishing cycles as the cone of the specialization map, SGA 7 XIII
(2.1.1)–(2.1.2); Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.5.2))
is compared with its twists by complexes pulled back from the base.

## Data

* `ChainTensorData τ` consists of maps of complexes
  `a K P : F K ⊗ F P ⟶ F (K ⊗ P)` and `b K P : G K ⊗ F P ⟶ G (K ⊗ P)`
  (with `F`, `G` applied degreewise), natural in `K` and in `P`, such that
  `(τ_K ▷ F P) ≫ b K P = a K P ≫ τ_{K ⊗ P}`.
* `Λ : D(C) ⥤ D(D)` together with an isomorphism
  `e : ιKFlat ⋙ Q ⋙ Λ ≅ ιKFlat ⋙ F.mapHomologicalComplex ⋙ Q` of functors on
  K-flat complexes.

## Construction

* `paste₄` composes four commutative squares; `triangleMap_comp_eq`
  compares two composites of maps of mapping cone triangles
  (`mappingCone.triangleMap`) from equalities of their components, using
  `DerivedCone.triangleMap_comp` and `DerivedCone.triangleMap_congr`.
* `coneUnitApp τ K` is the component at a complex `K` of
  `DerivedCone.derivedConeTriangleUnit τ`, the morphism from `Q` of the
  mapping cone triangle of `τ_K` to `T(Q K)`, with source and target written
  through `Q.mapTriangle` and `T`; `coneUnitApp_naturality` is its
  naturality.
* `tensorTriangleBifunctor D` is the functor `(T, Y) ↦ (- ⊗ Y)(T)` from
  triangles and objects of `D(D)` to triangles, the morphisms in `Y` being
  `DerivedCone.mapTriangleNatTrans` of `- ◁ g`.
* `chainConeTensorHom t K P`, for complexes `K` and `P`, is the composite of
  `tensorMappingConeTriangleHom` (module
  `Langlands.CategoryTheory.MappingConeTensorTriangle`: the mapping cone
  triangle of `τ_K` tensored with `Q (F P)`, compared with the mapping cone
  triangle of `τ_K ⊗ 𝟙`), `Q` of the map of mapping cone triangles given by
  the square `(a K P, b K P)`, and `coneUnitApp τ (K ⊗ P)`. It is natural in
  `K` (`chainConeTensorHom_naturality_left`) and in `P`
  (`chainConeTensorHom_naturality_right`): each is the pasting of the
  corresponding naturality of `tensorMappingConeTriangleHom`, of the
  naturality of `a` and `b` through `triangleMap_comp_eq`, and of
  `coneUnitApp_naturality`.
* `μIsoKFlat K P` is the tensorator `Q K ⊗ Q P ≅ Q (K ⊗ P)` of the
  localization functor for a K-flat complex `P`
  (`isIso_μ_of_kFlat_right`), with the naturality of its inverse in both
  variables (`μIsoKFlat_inv_naturality_left`, `_right`). `facApp τ I` is the
  component of `DerivedCone.derivedConeTriangleFac τ` at a K-injective
  complex `I` (from `T(Q I)` to `Q` of the mapping cone triangle of `τ_I`),
  and `eApp Λ e P` the component of `e` at a K-flat complex `P`, with their
  naturality (`facApp_naturality`, `eApp_naturality`).
* `dChainApp t Λ e I P`, for a K-injective `I` and a K-flat `P`, is the
  composite

  `T(Q I) ⊗ Λ(Q P) ⟶ T(Q I) ⊗ Q(F P) ⟶ Q(cone τ_I) ⊗ Q(F P) ⟶ T(Q(I ⊗ P)) ⟶ T(Q I ⊗ Q P)`

  of `- ◁ eApp`, `facApp ▷ -`, `chainConeTensorHom t I P` and `T` of the
  inverse of `μIsoKFlat`. `dChainApp_naturality_left` and
  `dChainApp_naturality_right` prove its naturality in `I` and in `P` by
  pasting four squares (`paste₄`): the naturality of
  `DerivedCone.mapTriangleNatTrans`, of `facApp` or `eApp`, of
  `chainConeTensorHom`, and of the inverse of `μIsoKFlat`.

## Descent to the derived category

* `sourceBifunctor τ Λ` is `(K, X) ↦ T(K) ⊗ Λ(X)` and `targetBifunctor τ`
  is `(K, X) ↦ T(K ⊗ X)`, bifunctors `D(C) ⥤ D(C) ⥤ Triangle (D(D))`.
* `dChain t Λ e` is the natural transformation with components `dChainApp`
  between the two bifunctors precomposed with `KInjectives.ι ⋙ Q` and
  `ιKFlat C ⋙ Q`.
* The functor `KInjectives.ι ⋙ Q` is a localization for the
  quasi-isomorphisms between K-injective complexes (an instance of the
  weil-conjectures package), and `ιKFlat C ⋙ Q` for the quasi-isomorphisms
  between K-flat complexes (the local instance `isLocalization_ιKFlat_Q`,
  from the weil-conjectures instance
  `DerivedCategory.isLocalizedEquivalence_localizerMorphismKFlat`). A
  bifunctor precomposed with two functors lifts itself along them
  (`liftingWhiskeringLeft₂`, the identity isomorphism).
* `derivedConeTensorHom t Λ e : sourceBifunctor τ Λ ⟶ targetBifunctor τ` is
  the natural transformation induced by `dChain t Λ e`
  (Mathlib's `Localization.lift₂NatTrans`). Each component is a morphism of
  triangles, so it commutes with the three maps of the triangles, including
  the connecting maps to the shifts. `derivedConeTensorHom_app_app`: its
  component at `(Q I, Q P)` for a K-injective `I` and a K-flat `P` is
  `dChainApp t Λ e I P` (from `Localization.lift₂NatTrans_app_app`).

By Mathlib's `Localization.natTrans₂_ext`, a natural transformation between
these bifunctors is determined by its components at the pairs `(Q I, Q P)`,
so identities involving `derivedConeTensorHom` reduce to identities of the
explicit composites `dChainApp`.
