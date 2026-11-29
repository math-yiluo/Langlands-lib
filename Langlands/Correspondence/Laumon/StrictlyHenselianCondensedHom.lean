import Langlands.Correspondence.Laumon.NearbyCycles
import Langlands.CategoryTheory.MapBijectivity
import Langlands.Cohomology.EtaleStrictlyHenselianHom
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.DerivedBaseChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ConstantRegular
import WeilConjectures.SixFunctors.ProEtale.BaseChange.UnboundedComparisonBaseChange
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
import WeilConjectures.SixFunctors.ProEtale.Comparison.ConstantSheaf
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.ConstantSheaf
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Coproducts
import WeilConjectures.SixFunctors.Etale.SmoothBaseChange.HigherDirectImage.FreeSheaf

/-!
# Morphisms from the regular module over a strictly henselian local ring

Let `T` be a finite discrete commutative ring, `Λ = T̲`, and let `Φ` be the equivalence between
module objects over `Λ` and sheaves of `T`-modules on the pro-étale site. On `Spec ℤ` let `Λ[0]`
be the regular module `Φ⁻¹(T̲)` (`Langlands.Henniart.Laumon.regularSpecZ`) placed in degree `0`.
For a scheme `Y` with structure map `π : Y ⟶ Spec ℤ`, `Φ(Lπ^*(Λ[0]))` is the comparison pullback
`ν^*` of the étale free sheaf `T[⊤]` on the final object placed in degree `0`
(`Langlands.Henniart.Laumon.regularSpecZPullbackIso`).

Let `R` be a strictly henselian local ring and `s : Spec Ω ⟶ Spec R` a point along which the
restriction of global sections of étale sheaves of `T`-modules is an isomorphism. For a complex
`N` of module objects on `Spec R` whose image under `Φ` is bounded below of étale origin, the
derived pullback `Ls^*` is bijective on morphisms `Lπ^*(Λ[0]) ⟶ N`
(`Langlands.Henniart.Laumon.bijective_leftDerivedUpperStar_map_regularSpecZ`). The proof moves the
question through `Φ`, which commutes with derived pullbacks
(`AlgebraicGeometry.ProEtale.finiteCoefficientDerivedUpperStarIso`), and through `ν^*`, which
commutes with derived pullbacks (`AlgebraicGeometry.ProEtale.leftDerivedUpperStarComparisonIsoUnbounded`)
and is fully faithful on bounded below targets
(`AlgebraicGeometry.ProEtale.bijective_comparisonUpperStar_mapDerivedCategory_map`), to the étale
statement `AlgebraicGeometry.Etale.bijective_upperStar_map_singleFreeSheafTerminal`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

/-- The regular module object `Λ_{Spec ℤ} = Φ⁻¹(T̲)` on `Spec ℤ`. -/
abbrev regularSpecZ :
    CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ.{u}) Ab.{u + 1})
      (condensedRingObj (Profinite.continuousMapRingObj T) specZ) :=
  (finiteCoefficientModEquivalence specZ T).inverse.obj
    ((constantSheaf (Scheme.ProEt.topology specZ) (ModuleCat.{u + 1} (ULift.{u + 1} T))).obj
      (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T)))

/-- Under `Φ`, the derived pullback to a scheme `Y` of the regular module of `Spec ℤ` placed in
degree `0` is the comparison pullback of the étale free sheaf `T[Y]` on the final object, placed in
degree `0`. -/
def regularSpecZPullbackIso (Y : Scheme.{u}) :
    (finiteCoefficientModEquivalence Y T).functor.mapDerivedCategory.obj
        (L((toSpecZ Y)^*⟦Profinite.continuousMapRingObj T⟧).obj
          ((DerivedCategory.singleFunctor _ 0).obj (regularSpecZ T))) ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Y).mapDerivedCategory.obj
        (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((Etale.freeSheaf (ULift.{u + 1} T) Y).obj (⊤_ Y.Etale)))) :=
  (finiteCoefficientDerivedUpperStarIso T (toSpecZ Y)).app _ ≪≫
    L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) (toSpecZ Y)).mapIso
      (((finiteCoefficientModEquivalence specZ T).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((finiteCoefficientModEquivalence specZ T).counitIso.app _ ≪≫
            ((constantSheafCompComparisonUpperStarIso _ specZ).app
              (ModuleCat.of (ULift.{u + 1} T) (ULift.{u + 1} T))).symm) ≪≫
        (((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) specZ
          ).mapDerivedCategorySingleFunctor 0).app _).symm) ≪≫
    (leftDerivedUpperStarComparisonIsoUnbounded (ULift.{u + 1} T) (toSpecZ Y)).symm.app _ ≪≫
    (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) Y).mapDerivedCategory.mapIso
      ((Etale.leftDerivedUpperStarIsoMapDerivedCategory _ (toSpecZ Y)).app _ ≪≫
        (((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) (toSpecZ Y)
          ).mapDerivedCategorySingleFunctor 0).app _) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((Etale.constantSheafCompUpperStarIso (ULift.{u + 1} T) (toSpecZ Y)).app _ ≪≫
            Etale.constantSheafIsoFreeSheafFinalObject (ULift.{u + 1} T) Y ≪≫
            (Etale.freeSheaf (ULift.{u + 1} T) Y).mapIso
              ((Etale.isTerminalFinalObject Y).uniqueUpToIso terminalIsTerminal)) ≪≫
        ((DerivedCategory.Plus.singleFunctorιIso _ 0).app _).symm)

/-- **Morphisms from the regular module over a strictly henselian local ring.** Let `R` be a
strictly henselian local ring and `s : Spec Ω ⟶ Spec R` a point along which restriction of global
sections of étale sheaves of `T`-modules is an isomorphism. For every complex `N` of module
objects on `(Spec R)_proét` whose image under `Φ` is bounded below of étale origin, the derived
pullback `Ls^*` is bijective on morphisms `Lπ^*(Λ[0]) ⟶ N` from the pullback of the regular module
of `Spec ℤ`. -/
theorem bijective_leftDerivedUpperStar_map_regularSpecZ (R : Type u) [CommRing R]
    [IsStrictlyHenselianLocalRing R] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of R))
    (hs : ∀ G, IsIso (Etale.globalSectionsUpperStarMap (ModuleCat.{u + 1} (ULift.{u + 1} T)) s G))
    (N : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of R)))
      Ab.{u + 1}) (condensedRingObj (Profinite.continuousMapRingObj T) (Spec (.of R)))))
    (hN : DerivedCategory.plusEtaleOrigin (ModuleCat.{u + 1} (ULift.{u + 1} T)) _
      ((finiteCoefficientDerivedEquivalence _ T).functor.obj N)) :
    Function.Bijective (L((s)^*⟦Profinite.continuousMapRingObj T⟧).map :
      (L((toSpecZ (Spec (.of R)))^*⟦Profinite.continuousMapRingObj T⟧).obj
          ((DerivedCategory.singleFunctor _ 0).obj (regularSpecZ T)) ⟶ N) → _) := by
  obtain ⟨K', hK', ⟨eK⟩⟩ := hN
  let B : DerivedCategory.Plus (Sheaf (Spec (.of R)).smallEtaleTopology
      (ModuleCat.{u + 1} (ULift.{u + 1} T))) := ⟨K', hK'⟩
  -- through `Φ`
  refine (Langlands.CategoryTheory.bijective_map_iff_of_square _
    L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s)
    (finiteCoefficientModEquivalence _ T).functor.mapDerivedCategory
    (finiteCoefficientModEquivalence _ T).functor.mapDerivedCategory
    (finiteCoefficientDerivedUpperStarIso T s)
    ((finiteCoefficientDerivedEquivalence _ T).fullyFaithfulFunctor.map_bijective _ _)
    ((finiteCoefficientDerivedEquivalence _ T).fullyFaithfulFunctor.map_bijective _ _)).2 ?_
  -- the objects are of étale origin
  refine (Langlands.CategoryTheory.bijective_map_iff_of_iso _
    (regularSpecZPullbackIso T (Spec (.of R))) eK.symm).2 ?_
  -- through `ν^*`
  have hB' : DerivedCategory.TStructure.t.plus
      (L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s).obj K') :=
    DerivedCategory.TStructure.t.plus.prop_of_iso
      ((Etale.leftDerivedUpperStarIsoMapDerivedCategory _ s).app K').symm
      (D+(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s).obj B).property
  refine (Langlands.CategoryTheory.bijective_map_iff_of_square
    L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s) _
    (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) (Spec (.of R))).mapDerivedCategory
    (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) (Spec (.of Ω))).mapDerivedCategory
    (leftDerivedUpperStarComparisonIsoUnbounded (ULift.{u + 1} T) s)
    (bijective_comparisonUpperStar_mapDerivedCategory_map _ _ hK')
    (bijective_comparisonUpperStar_mapDerivedCategory_map _ _ hB')).1 ?_
  -- from the derived pullback to the bounded below derived categories
  refine (Langlands.CategoryTheory.bijective_map_iff_of_natIso
    (Etale.leftDerivedUpperStarIsoMapDerivedCategory _ s) _ _).2 ?_
  refine (Langlands.CategoryTheory.bijective_map_iff_of_square
    D+(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s)
    (Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s).mapDerivedCategory
    DerivedCategory.Plus.ι DerivedCategory.Plus.ι
    (Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) s).mapDerivedCategoryPlusCompatibility
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ B)
    (DerivedCategory.TStructure.t.plus.fullyFaithfulι.map_bijective _ _)).1 ?_
  exact Etale.bijective_upperStar_map_singleFreeSheafTerminal R s hs B

end Langlands.Henniart.Laumon
