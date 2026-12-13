import Langlands.Geometry.EtaleProEtaleCohomologyComparison

/-!
# Inverse image in the étale to pro-étale cohomology comparison
-/

noncomputable section

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.EtaleProEtaleCohomologyComparison

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Abelian
open EtaleDerivedSections EtaleInverseImage EtaleCoefficientUniverseLift
open EtaleConstantUnitPullback
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)

attribute [local instance high] hasExt_moduleSheaf hasExt_sheafEtaleLift
  hasExt_sheafEtaleAb hasExt_sheafProEtAb

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (R : Type u) [CommRing R]

private abbrev abPull := ProEtale.upperStar Ab.{u + 1} f
private abbrev abComparison (Z : Scheme.{u}) := ProEtale.comparisonUpperStar Ab.{u + 1} Z
private abbrev comparisonIso := ProEtale.comparisonUpperStarUpperStarIso Ab.{u + 1} f
private abbrev liftedForget (Z : Scheme.{u}) := Etale.sheafForget₂ (LiftRing R) Z

/-- Inverse image on abelian pro-étale sheaves commutes with the functor from étale
module sheaves. -/
def proEtaleFunctorUpperStar :
    proEtaleFunctor R X ⋙ abPull f ⟶ inverseImage f R ⋙ proEtaleFunctor R Y where
  app M :=
    (comparisonIso f).hom.app ((liftedForget R X).obj ((sheafLift R X).obj M)) ≫
    (abComparison Y).map
      ((Etale.upperStarForget₂ (LiftRing R) f).app ((sheafLift R X).obj M) ≫
        (liftedForget R Y).map ((liftUpperStarMate R f).app M))
  naturality {M N} a := by
    have hν := (comparisonIso f).hom.naturality
      ((liftedForget R X).map ((sheafLift R X).map a))
    have hF := (Etale.upperStarForget₂ (LiftRing R) f).naturality ((sheafLift R X).map a)
    have hL := (liftUpperStarMate R f).naturality a
    simp only [Functor.comp_map] at hν hF hL
    simp only [Functor.comp_map, proEtaleFunctor, Category.assoc, reassoc_of% hν]
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((comparisonIso f).hom.app _ ≫ (abComparison Y).map ·)
    rw [reassoc_of% hF, ← Functor.map_comp, hL, Functor.map_comp, Category.assoc]

private theorem transported_iso_unit {A B : Type*} [Category A] [Category B]
    (F : A ⥤ B) {U V : A} {P Q W : B} (a : P ≅ Q) (b : Q ≅ W) (c : F.obj V ≅ W)
    (d : U ≅ V) :
    (a ≪≫ b ≪≫ c.symm ≪≫ F.mapIso d.symm).hom ≫ F.map d.hom ≫ c.hom = a.hom ≫ b.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

private theorem unit_comparisonUpperStar_inverseImage :
    (ProEtale.upperStarConstantIntIso f).hom ≫
      (abPull f).map (ProEtale.constantIntIsoComparisonUpperStar X).hom ≫
      (comparisonIso f).hom.app _ =
    (ProEtale.constantIntIsoComparisonUpperStar Y).hom ≫
      (abComparison Y).map (constantIntUpperStarIso f).hom := by
  exact transported_iso_unit (abPull f) (ProEtale.constantIntIsoComparisonUpperStar Y)
    ((abComparison Y).mapIso (constantIntUpperStarIso f))
    ((comparisonIso f).app _) (ProEtale.constantIntIsoComparisonUpperStar X)

/-- The class of `1` in abelian pro-étale cohomology is preserved by inverse image. -/
theorem proEtaleUnit_upperStar :
    (ProEtale.upperStarConstantIntIso f).hom ≫ (abPull f).map (proEtaleUnit R X) ≫
        (proEtaleFunctorUpperStar f R).app (unitSheaf X R) =
      proEtaleUnit R Y ≫ (proEtaleFunctor R Y).map (EtaleCohomologyExt.unitPullback f R) := by
  have hu (Z : Scheme.{u}) : proEtaleUnit R Z = (ProEtale.constantIntIsoComparisonUpperStar Z).hom ≫
      (abComparison Z).map (etaleUnit R Z) := rfl
  have hn := (comparisonIso f).hom.naturality (etaleUnit R X)
  simp only [Functor.comp_map] at hn
  have h := congrArg (abComparison Y).map (etaleUnit_pullback R f)
  simp only [Functor.map_comp] at h
  simp only [proEtaleFunctorUpperStar, hu, Functor.map_comp, Category.assoc, reassoc_of% hn,
    reassoc_of% (unit_comparisonUpperStar_inverseImage f), proEtaleFunctor, Functor.comp_map, h]

/-- Étale and abelian pro-étale Ext classes have the same inverse image under the
cohomology comparison. -/
theorem extToProEtaleH_inverseImage (M : ModuleSheaf X R) (q : ℕ) (x : Ext (unitSheaf X R) M q) :
    extToProEtaleH R Y ((inverseImage f R).obj M) q
      ((inverseImage f R).mapExtComp (EtaleCohomologyExt.unitPullback f R) M q x) =
    Sheaf.H.map ((proEtaleFunctorUpperStar f R).app M) q
      (ProEtale.cohomologyMap f _ q (extToProEtaleH R X M q x)) := by
  change (proEtaleFunctor R Y).mapExtComp _ _ q ((inverseImage f R).mapExtComp _ M q x) =
    (((abPull f).mapExtComp (ProEtale.upperStarConstantIntIso f).hom _ q)
      ((proEtaleFunctor R X).mapExtComp _ M q x)).comp
        (Ext.mk₀ ((proEtaleFunctorUpperStar f R).app M)) (add_zero q)
  rw [mapExtComp_mapExtComp, mapExtComp_mapExtComp, mapExtComp_comp_mk₀_app,
    Category.assoc, proEtaleUnit_upperStar]

end Langlands.Geometry.EtaleProEtaleCohomologyComparison
