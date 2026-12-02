# Detecting isomorphisms of bounded below derived categories by a projective generator

The module `Langlands.CategoryTheory.DerivedPlusGeneratorDetection` collects
general facts about bijectivity of composition maps on `Hom` sets in derived
categories. Its main use is to turn a statement about maps on `Ext` groups into
the invertibility of a right derived functor applied to the unit of a derived
adjunction (see [PullbackExt](../Cohomology/EtaleSmoothProperInertia/PullbackExt.md)).
It is internal: every result is a formal consequence of the definitions and of
the cited Mathlib, weil-conjectures and Library results, and none is taken from
the literature. The transport of bijectivity along adjunctions, shifts,
isomorphisms of objects and commuting squares of functors is taken from the
Library's module `Langlands.CategoryTheory.MapBijectivity`
(`bijective_comp_iff_of_adjunction`, `bijective_comp_shift_iff`,
`bijective_map_iff_of_iso`, `bijective_map_iff_of_square`,
`bijective_map_shift_left_iff`). Changing the source object of a composition
map along an isomorphism, and passing a composition map through a fully
faithful functor, are done inside the proofs. There the composition map is
conjugated by Mathlib's bijections `Iso.homCongr` and
`Functor.FullyFaithful.homEquiv`.

The weil-conjectures module
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.DualizingFieldChange.Proper`
states both facts as `CategoryTheory.bijective_comp_iff_of_iso` and
`CategoryTheory.Functor.FullyFaithful.bijective_comp_map_iff`. This module does
not import it, because importing it changes instance resolution in every module
that imports this one. Among the modules it imports,
`WeilConjectures.SmoothPurity.CompletedCoefficientPushforward.CompletedCoefficientPushforwardModels`
declares `WeilConjectures.CompletedCoefficientPushforward.hasDerived`, a
`HasDerivedCategory` instance for every abelian category, with priority `10000`.
`WeilConjectures.AlgebraicGeometry.CoefficientEtaleStalkFlat` declares a
sheafification instance for small étale sites with coefficients in
`ModuleCat.{max v (u + 1)} B`. With these instances, the derived category of a
category of étale sheaves is taken in a different universe, and
`constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)` no longer elaborates.

## Composition with the unit of an adjunction

In the section `Bijective`, for categories `C` and `D`:

- `bijective_comp_unit_iff`: for an adjunction `L ⊣ G`, composing with the unit
  `K ⟶ G L K` on `Hom(W, K)` is bijective exactly when `L.map` is bijective on
  `Hom(W, K)`. The proof writes the first map as the adjunction bijection after
  `L.map`.

## Detection by a projective object

In the section `Generator`, `C` is abelian with a derived category.

- `isIso_of_bijective_comp_shift`: let `P` be projective, and suppose that a
  morphism `g` of `C` is invertible whenever `x ↦ x ≫ g` is bijective on
  `Hom(P, -)`. Then a morphism `f : X ⟶ Y` of `D(C)` is invertible as soon as
  composition with `f` is bijective on `Hom(P[0]⟦n⟧, -)` for every `n : ℤ`.
  Proof: by `DerivedCategory.isIso_iff` it suffices that every homology functor
  inverts `f`. The degree `n` homology of `f` is the degree `0` homology of
  `f⟦n⟧`. By weil-conjectures' `DerivedCategory.singleFunctorZeroHomEquiv`,
  morphisms `P[0] ⟶ K` are morphisms `P ⟶ H⁰(K)` for projective `P`. Composition
  with `H⁰(f⟦n⟧)` on `Hom(P, -)` is therefore conjugate to composition with
  `f⟦n⟧` on `Hom(P[0], -)`. By the Library's `bijective_comp_shift_iff` this is
  bijective exactly when composition with `f` on `Hom(P[0]⟦-n⟧, -)` is, which is
  the hypothesis for `-n`.
- `isIso_of_bijective_comp_shift_plus`: the same for `D⁺(C)`. Since the
  inclusion `ι = DerivedCategory.Plus.ι` is fully faithful, it suffices that
  `ι(f)` is invertible in `D(C)`, and the previous result applies to `ι(f)`.
  Let `e : P[0]⟦n⟧ ≅ ι(P[0]⟦n⟧)` be built from `singleFunctorιIso` and the shift
  compatibility of `ι`. For every `Z`, `Hom(P[0]⟦n⟧, Z)` in `D⁺(C)` is in
  bijection with `Hom(P[0]⟦n⟧, ι(Z))` in `D(C)`: first apply `ι`
  (`Functor.FullyFaithful.homEquiv`), then compose with `e.hom`
  (`Iso.homCongr`). These bijections turn composition with `f` into
  composition with `ι(f)`, by `Functor.FullyFaithful.map_preimage`.
- `isIso_of_bijective_comp_self`: for a ring `R`, composition on
  `Hom(R, -)` detects isomorphisms of `R`-modules. The proof conjugates
  composition with `g : M ⟶ N` by the evaluation-at-`1` equivalences
  `Hom(R, M) ≃ M` and `Hom(R, N) ≃ N`, which are weil-conjectures'
  `ModuleCat.selfHomAddEquiv` (module
  `WeilConjectures.Mathlib.CategoryTheory.Preadditive.Yoneda.Basic`). The
  conjugate is the underlying map of `g`.
- `isIso_rightDerivedFunctorPlus_map_of_bijective`: let `E ⊣ H` with
  `E : ModuleCat R ⥤ A` exact and `A` abelian with enough injectives. A morphism
  `φ` of `D⁺(A)` is inverted by `H.rightDerivedFunctorPlus` as soon as
  composition with `φ` is bijective on `Hom(E(R)[0]⟦n⟧, -)` for every `n`. The
  proof applies the previous two results to `R`, which is projective by
  Mathlib's instance `ModuleCat.projective_of_categoryTheory_projective` (`R`
  is free over itself), and moves across the derived
  adjunction `Adjunction.derivedPlus` of weil-conjectures with the Library's
  `bijective_comp_iff_of_adjunction`. There
  `D⁺(E)(R[0]⟦n⟧) ≅ E(R)[0]⟦n⟧` by `mapDerivedCategoryPlusSingleFunctor` and the
  shift compatibility of `D⁺(E)`. Conjugating by the bijections `Iso.homCongr`
  of this isomorphism identifies composition with `φ` on the two sources.

## Functors on `Ext` groups

In the section `ExtMap`, `F : C ⥤ D` is an exact functor between abelian
categories with derived categories, and `Abelian.Ext` carries Mathlib's
`Ext.mapExactFunctor F`.

- `bijective_mapExactFunctor_iff`: `F` is bijective on `Ext^m(X, Y)` exactly
  when the derived functor `F.mapDerivedCategory` is bijective on
  `Hom(X[0], Y[0]⟦m⟧)`. This is Mathlib's `Ext.mapExactFunctor_hom` read through
  `Ext.homEquiv`.
- `bijective_mapExactFunctor_iff_plus`: the same with
  `F.mapDerivedCategoryPlus` on `Hom(X[0]⟦-m⟧, Y[0])` in `D⁺`. The proof passes
  to `D` along the square `mapDerivedCategoryPlusCompatibility`, whose vertical
  functors are the fully faithful inclusion `DerivedCategory.Plus.ι : D⁺ ⥤ D`
  (`bijective_map_iff_of_square`). It identifies the objects with
  `bijective_map_iff_of_iso` and moves the shift to the target with
  `bijective_map_shift_left_iff`.
- `bijective_mapDerivedCategoryPlus_map_of_bijective_mapExactFunctor`: if `F`
  is bijective on all `Ext^m(X, Y)`, then `F.mapDerivedCategoryPlus` is
  bijective on `Hom(X[0]⟦n⟧, Y[0])` for every `n : ℤ`. For `n ≤ 0` this is the
  previous result. For `n > 0` the proof passes to `D` in the same way, and
  there both `Hom` sets vanish by the t-structure
  (`DerivedCategory.TStructure.t.zero`), since `X[0]⟦n⟧` is concentrated in
  degree `-n < 0`. For the target this uses that `F.mapDerivedCategory` is
  t-exact (`isLE_mapDerivedCategory_obj`, `isGE_mapDerivedCategory_obj`).
