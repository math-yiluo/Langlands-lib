# Cohomology sheaves of a finite direct image

Module `Langlands.Correspondence.Laumon.FiniteLowerShriekCohomologySheaf`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`curveCohomologySheafFiniteLowerShriekIso ℓ f K i`: let `k` be a field with
`ringChar k` prime and different from the prime `ℓ`, `X`, `Y` separated, quasi-compact schemes
locally of finite type over `k`, `f : Y ⟶ X` a morphism over `k` with `f.left` finite, `K` a
bounded constructible `ℓ`-adic complex on `Y` and `i` an integer. Then

`curveCohomologySheaf ℓ X (f_! K) i ≅ f_* (curveCohomologySheaf ℓ Y K i)`

as `ℓ`-adic sheaves on `X`, where `f_!` is `boundedConstructibleLowerShriek ℓ f`, `f_*` is the
direct image `(f.left)_*ᵃ[ℓ]` of `ℓ`-adic sheaves and `curveCohomologySheaf`
(`Langlands.Correspondence.Laumon.EulerPoincare`) is the `i`-th cohomology sheaf.

This is the vanishing of the higher direct images of a finite morphism used by Raynaud,
Séminaire Bourbaki 286 (`raynaud-1965-bourbaki-286-euler-poincare`), §4, proof of Lemme 1
(printed p. 134): "f étant fini, `R^q f_* A'` est nul pour `q > 0`".

## Proof

The isomorphism is the composite of the following, from weil-conjectures:

1. `f_! ≅ Rf_*` on bounded constructible complexes for proper `f`
   (`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl`; a finite morphism is proper).
2. `Rf_*` on bounded constructible complexes is the restriction of the right derived functor of
   the direct image `G = CondensedRing.lowerStar` of module objects
   (`boundedConstructibleLowerStarCompatibility`).
3. `G` is exact for finite `f` of finite presentation
   (`CondensedRing.preservesFiniteColimits_lowerStar_of_isFinite`; `f` is locally of finite
   presentation since `X` is locally noetherian), so its right derived functor is `G` applied
   degreewise (`Functor.rightDerivedFunctorIsoMapDerivedCategory`), and taking cohomology
   commutes with it (`Functor.mapDerivedCategoryHomologyFunctorIso`).
4. The equivalence between module objects and `ℓ`-adic sheaves commutes with direct images
   (`condensedModInverseCompAdicLowerStarIso`).
