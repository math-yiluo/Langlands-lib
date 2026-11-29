# Morphisms from the regular module over a strictly henselian local ring

Let `T` be a finite discrete commutative ring and `Λ = T̲` its condensed coefficient ring
(`Profinite.continuousMapRingObj T`). For a scheme `Y` write
`Φ_Y = AlgebraicGeometry.ProEtale.finiteCoefficientModEquivalence Y T` for the equivalence between
module objects over `Λ_Y` and sheaves of `T`-modules on `Y_proét`, `ν_Y^*` for the comparison
pullback from étale to pro-étale sheaves, and `π_Y : Y ⟶ Spec ℤ` for the structure map.

The module `Langlands.Correspondence.Laumon.StrictlyHenselianCondensedHom` contains:

- `Langlands.Henniart.Laumon.regularSpecZ T`: the module object `Φ⁻¹(T̲)` on `Spec ℤ`, the image of
  the constant sheaf `T̲` of the regular module (isomorphic to the regular module `Λ_{Spec ℤ}` by
  `AlgebraicGeometry.ProEtale.regularIsoInverseConstant`).
- `Langlands.Henniart.Laumon.regularSpecZPullbackIso T Y`: an isomorphism
  `D(Φ_Y)(Lπ_Y^*(Φ⁻¹(T̲)[0])) ≅ D(ν_Y^*)(T[⊤][0])` in `D(Y_proét, T)`, where `T[⊤]` is the étale
  free sheaf on the terminal object of `Y_ét` and `T[⊤][0]` is taken in `D⁺(Y_ét, T)`.
- `Langlands.Henniart.Laumon.bijective_leftDerivedUpperStar_map_regularSpecZ T R s hs N hN`: let `R`
  be a strictly henselian local ring, `Ω` a separably closed field and `s : Spec Ω ⟶ Spec R` a
  morphism along which the restriction of global sections of every étale sheaf of `T`-modules on
  `Spec R` is an isomorphism (`hs`). Let `N` be a complex of `Λ`-module objects on
  `(Spec R)_proét` such that `D(Φ)(N)` is bounded below of étale origin
  (`DerivedCategory.plusEtaleOrigin`, `hN`). Then the derived pullback `Ls^*` is bijective on
  morphisms `Lπ^*(Φ⁻¹(T̲)[0]) ⟶ N`.

## Proofs

`regularSpecZPullbackIso` composes:
the commutation of `D(Φ)` with derived pullbacks
(`AlgebraicGeometry.ProEtale.finiteCoefficientDerivedUpperStarIso`); on `Spec ℤ`,
`D(Φ)(Φ⁻¹(T̲)[0]) ≅ T̲[0]` (the counit of `Φ`) and `T̲ ≅ ν^*(T̲_ét)`
(`AlgebraicGeometry.ProEtale.constantSheafCompComparisonUpperStarIso`), with the compatibility of
the functors induced on derived categories with `[0]` (`Functor.mapDerivedCategorySingleFunctor`);
the commutation of `ν^*` with derived pullbacks
(`AlgebraicGeometry.ProEtale.leftDerivedUpperStarComparisonIsoUnbounded`); on `Y_ét`, the
identification of the derived pullback with the pullback
(`AlgebraicGeometry.Etale.leftDerivedUpperStarIsoMapDerivedCategory`), the pullback of a constant
sheaf (`AlgebraicGeometry.Etale.constantSheafCompUpperStarIso`), the constant sheaf as the free
sheaf on the final object (`AlgebraicGeometry.Etale.constantSheafIsoFreeSheafFinalObject`), the
final object as the terminal object (`AlgebraicGeometry.Etale.isTerminalFinalObject`), and
`DerivedCategory.Plus.singleFunctorιIso`.

For `bijective_leftDerivedUpperStar_map_regularSpecZ`, the hypothesis `hN` gives `K'` in
`D⁺((Spec R)_ét, T)` with `D(ν^*) K' ≅ D(Φ) N`; let `B` be `K'` as an object of `D⁺`. The
bijectivity is moved in five steps, each an application of
`Langlands.CategoryTheory.bijective_map_iff_of_square`, `bijective_map_iff_of_iso` or
`bijective_map_iff_of_natIso` from `Langlands.CategoryTheory.MapBijectivity`:

1. through `D(Φ)`, along the square `Ls^* ⋙ D(Φ_Ω) ≅ D(Φ_R) ⋙ Ls^*`
   (`finiteCoefficientDerivedUpperStarIso`), `D(Φ)` being an equivalence
   (`finiteCoefficientDerivedEquivalence`);
2. along the isomorphisms `regularSpecZPullbackIso` of the source and `D(ν^*) K' ≅ D(Φ) N` of
   the target;
3. through `D(ν^*)`, along the square `Ls^*_ét ⋙ D(ν_Ω^*) ≅ D(ν_R^*) ⋙ Ls^*`
   (`leftDerivedUpperStarComparisonIsoUnbounded`); `D(ν^*)` is bijective on morphisms into a
   bounded below object (`AlgebraicGeometry.ProEtale.bijective_comparisonUpperStar_mapDerivedCategory_map`),
   which applies to `K'` and to `Ls^*_ét K' ≅ D(s^*) K'`, bounded below since `s^*` is exact;
4. from `Ls^*_ét` to `D(s^*)` (`Etale.leftDerivedUpperStarIsoMapDerivedCategory`);
5. from `D(s^*)` to `D⁺(s^*)`, along `D⁺(s^*) ⋙ ι = ι ⋙ D(s^*)`
   (`Functor.mapDerivedCategoryPlusCompatibility`), the inclusion `ι : D⁺ ⥤ D` being fully faithful.

The remaining statement, bijectivity of `D⁺(s^*)` on `Hom(T[⊤][0], B)`, is
`AlgebraicGeometry.Etale.bijective_upperStar_map_singleFreeSheafTerminal` (module
`Langlands.Cohomology.EtaleStrictlyHenselianHom`).
