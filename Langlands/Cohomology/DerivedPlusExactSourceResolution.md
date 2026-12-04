# Derived comparisons along an exact source functor, computed by lifts of resolutions

The module `Langlands.Cohomology.DerivedPlusExactSourceResolution` computes the
derived comparison `derivedComplexComparison T F G τ` of
`Langlands.Cohomology.DerivedPlusExactSource` on an object represented with an
injective resolution. The image `T(J^•)` of an injective resolution `J` of `B`
need not be injective. It is compared with an arbitrary injective resolution of
`T B` through a cochain map compatible with the augmentations.

The module generalizes `Langlands.Geometry.EtaleDerivedResolutionLift`. That
module proves the same statement for the pullback on étale cohomology, where
`T` is the inverse image along a morphism of schemes and `τ` is the section
pullback. Here `T`, `F`, `G` and `τ` are arbitrary.

All declarations are in the namespace
`Langlands.Cohomology.DerivedPlusExactSource`.

## Setting

- `C`, `D`, `E` are abelian categories with derived categories (morphism
  universes `wC`, `wD`, `wE`). `C` has enough injectives everywhere and `D`
  has enough injectives in the main results.
- `T : C ⥤ D` is additive and preserves finite limits and finite colimits
  (an exact functor).
- `F : C ⥤ E` and `G : D ⥤ E` are additive.
- `τ : F ⟶ T ⋙ G` is a natural transformation.

The derived comparison `derivedComplexComparison T F G τ` is the map of
bounded-below derived objects `R F (B) ⟶ R G (T B)` induced by `τ` through the
universal property of right derivation. The data below are an object `B : C`,
an injective resolution `J` of `B`, an injective resolution `I'` of `T B`, and
a cochain map (of complexes indexed by `ℕ`)

```text
lam : T(J^•) ⟶ I'^•
```

satisfying `hlam`: the image of the augmentation of `J` under `T`,
`AcyclicResolution.mapResolutionAugmentation T J.ι`, followed by `lam`, equals
the augmentation `I'.ι`. Since `T` is exact, `T(J^•)` is a resolution of `T B`,
so such a lift exists (for instance `AcyclicResolution.lift`). The results hold
for every such `lam`.

## Main results

`derivedComplexComparison_resolutionLift` proves the derived square

```text
(derivedComplexComparison T F G τ).app B ≫ (imageResolutionIso G I').hom =
  (imageResolutionIso F J).hom ≫ Q.map (resolutionLiftSquarePlus T F G τ J I' lam)
```

in the bounded-below derived category of `E`. Here `imageResolutionIso`
(module `Langlands.Cohomology.DerivedPlusSource`) identifies the right-derived
object with the localized image of the extended resolution.

`homology_derivedComplexComparison_resolutionLift` proves, for every `q : ℕ`,

```text
(J.isoRightDerivedObj F q).inv ≫ (homologyNatIso F q).inv.app B ≫
    H^q(derivedComplexComparison T F G τ).app B ≫ (homologyNatIso G q).hom.app (T B) =
  homologyMap (τ on J^•) q ≫ AcyclicResolution.comparison G I' lam q
```

Here `H^q` is `DerivedCategory.Plus.homologyFunctor E q` and `homologyNatIso`
is `DerivedPlus.homologyNatIso`. The first map is Mathlib's identification of
`R^q F B` with the homology of `F(J^•)`. `τ on J^•` is the cochain map
`F(J^•) ⟶ G(T(J^•))` with components `τ.app (J.X n)`. So, on the class of a
cocycle of `F(J^•)`, the degree-`q` derived comparison is the class of its
image under `τ`, carried into `R^q G (T B)` by the comparison map of `lam`:
the homology map of `G(lam)` followed by Mathlib's inverse identification for
`I'`.

## Auxiliary declarations

- `resolutionLiftPlus`: the extension of `lam` by zero to a map of
  bounded-below integer-indexed complexes `T(resolutionPlus J) ⟶
  resolutionPlus I'`, through `mapExtendIso`.
- `resolutionLiftPlus_augmentation`: under `hlam`, the image under `T` of the
  singleton-to-resolution map of `J`, followed by `resolutionLiftPlus`, is the
  singleton comparison `T.mapCochainComplexSingleFunctor 0` followed by the
  singleton-to-resolution map of `I'`. The proof reduces to degree `0` with
  `HomologicalComplex.from_single_hom_ext` and uses
  `mapExtendIso_inv_f_comp_extendXIso_hom` of
  `Langlands.Geometry.EtaleDerivedResolutionLift`.
- `mapDerivedPlus_singleIsoOfResolution_lift`: the exact derived image of the
  singleton-to-resolution isomorphism of `J`, the representative comparison
  `mapDerivedPlusFactors T` and the localized `resolutionLiftPlus` compose to
  the derived singleton comparison `mapDerivedPlusSingleIso T 0` followed by
  the singleton-to-resolution isomorphism of `I'`. It follows from
  `resolutionLiftPlus_augmentation`, naturality of `mapDerivedPlusFactors`,
  `singleIsoOfResolution_hom_eq_localized_augmentation` and Mathlib's
  compatibility of `mapDerivedCategoryFactors` with
  `mapDerivedCategorySingleFunctor`.
- `resolutionLiftSquare`: the cochain map `F(J^•) ⟶ G(I'^•)`, the termwise
  comparison `τ` on `J^•` followed by `G(lam)`.
- `resolutionLiftSquarePlus`: its extension by zero, as a map between the
  images `imageResolution F J ⟶ imageResolution G I'`.
- `termwise_resolutionLift`: on bounded-below complexes, the termwise
  comparison `τ` on `resolutionPlus J`, followed by `G` of
  `resolutionLiftPlus` and the extension comparison
  `imageResolutionComparison G I'`, equals `imageResolutionComparison F J`
  followed by `resolutionLiftSquarePlus`. The proof uses the naturality laws
  `extendMapIso_hom_app` and `extendMapIso_hom_naturality` of extension by
  zero (module `Langlands.Cohomology.ExtendMap`).

The module also has private lemmas. `compositeIso` restates the private
identification of `T.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus` with
`(T ⋙ G).mapCochainComplexPlus` used in the definition of `comparisonUnit`.
`comparisonUnit_app'` writes the comparison unit on a complex representative
as the termwise comparison, then the right-derived unit of `G`, then the
exact derived image. `homologyNatIso_inv_app_eq` computes
`homologyNatIso` with an arbitrary injective resolution.

## Proof of the derived square

`derivedComplexComparison_resolutionLift` unfolds the derived comparison into
`rightDerivedComparison` at the singleton complex of `B`, followed by `G`'s
right derivative of `mapDerivedPlusSingleIso`. Naturality of
`rightDerivedComparison` for the singleton-to-resolution isomorphism of `J`,
together with `mapDerivedPlus_singleIsoOfResolution_lift`, moves the equation
to the resolution `resolutionPlus J`. There the right-derived unit of `F` is an
isomorphism, so it can be cancelled. Then `rightDerivedComparison_fac` and
`comparisonUnit_app'` express the comparison on the representative. Naturality
of `G`'s right-derived unit for `resolutionLiftPlus` and
`termwise_resolutionLift` finish the proof.

`homology_derivedComplexComparison_resolutionLift` writes both
`homologyNatIso` components through `homologyIso` and `imageHomologyIso_comp`
(module `Langlands.Cohomology.DerivedPlusSource`). It applies
`derivedComplexComparison_resolutionLift` and converts the localized
`resolutionLiftSquarePlus` into the homology map of `resolutionLiftSquare` with
`imageHomologyIso_extendMap` (module
`Langlands.Geometry.EtaleDerivedResolutionLift`). The result is the composite
in the statement, by the definition of `AcyclicResolution.comparison`.

## Provenance

The module is an internal categorical result about the Library's construction
of derived comparisons along exact functors, of extension by zero and of
comparison maps of acyclic resolutions. It asserts no external literature
theorem. Mathematically it is the standard description of a map of right
derived functors, induced by a natural transformation, through a cochain map
between resolutions.

## Checks

`lean_check` compiles the module without errors or warnings. The theorem `resolutionComparison_cohomologyPushforwardMap` of
`Langlands.Cohomology.TopologicalCohomologyPullbackResolution` depends on
`homology_derivedComplexComparison_resolutionLift` and uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`. So the results of this module
used there need no other axioms.
