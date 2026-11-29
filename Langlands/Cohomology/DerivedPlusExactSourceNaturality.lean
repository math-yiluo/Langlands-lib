import Langlands.Cohomology.DerivedPlusExactSourceCoherence

/-! # Naturality of bounded-below comparisons in the exact source functor -/

noncomputable section

universe uC vC wC uD vD wD uB vB wB

namespace Langlands.Cohomology.DerivedPlusExactSource

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {T U : C ⥤ D} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (ρ : T ⟶ U)

/-- A natural transformation of exact functors acts on their bounded-below derived functors. -/
def mapDerivedPlusNatTrans : mapDerivedPlus T ⟶ mapDerivedPlus U where
  app A := (DerivedCategory.Plus.ι (C := D)).preimage (ρ.mapDerivedCategory.app A.obj)
  naturality {_ _} a := by
    apply (DerivedCategory.Plus.ι (C := D)).map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    exact ρ.mapDerivedCategory.naturality a.hom

/-- The induced map on a complex representative is the localization of the termwise map. -/
theorem mapDerivedPlusNatTrans_app_Q_obj (A : CochainComplex.Plus C) :
    (mapDerivedPlusNatTrans ρ).app (DerivedCategory.Plus.Q.obj A) =
      (mapDerivedPlusFactors T).hom.app A ≫
        DerivedCategory.Plus.Q.map (ρ.mapCochainComplexPlus.app A) ≫
        (mapDerivedPlusFactors U).inv.app A := by
  apply (DerivedCategory.Plus.ι (C := D)).map_injective
  simp only [Functor.map_comp]
  change _ = (DerivedCategory.Plus.ι (C := D)).map ((mapDerivedPlusFactors T).hom.app A) ≫
    DerivedCategory.Q.map ((CochainComplex.Plus.ι D).map (ρ.mapCochainComplexPlus.app A)) ≫
    (DerivedCategory.Plus.ι (C := D)).map ((mapDerivedPlusFactors U).inv.app A)
  simp only [mapDerivedPlusNatTrans, mapDerivedPlusFactors, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, Functor.preimageIso_hom, Functor.preimageIso_inv,
    Functor.map_preimage]
  exact ρ.mapDerivedCategory_app_Q_obj A.obj

/-- On single complexes the induced map is the single complex of the coefficient map,
using the canonical identifications. -/
theorem mapDerivedPlusNatTrans_app_single_obj (A : C) (n : ℤ) :
    (mapDerivedPlusNatTrans ρ).app ((DerivedCategory.Plus.singleFunctor C n).obj A) ≫
        (mapDerivedPlusSingleIso U n).hom.app A =
      (mapDerivedPlusSingleIso T n).hom.app A ≫
        (DerivedCategory.Plus.singleFunctor D n).map (ρ.app A) := by
  apply (DerivedCategory.Plus.ι (C := D)).map_injective
  simp only [Functor.map_comp, mapDerivedPlusNatTrans, mapDerivedPlusSingleIso,
    NatIso.ofComponents_hom_app, Functor.preimageIso_hom, Functor.map_preimage]
  change ρ.mapDerivedCategory.app ((DerivedCategory.singleFunctor C n).obj A) ≫
      (U.mapDerivedCategorySingleFunctor n).hom.app A =
    (T.mapDerivedCategorySingleFunctor n).hom.app A ≫
      (DerivedCategory.singleFunctor D n).map (ρ.app A)
  rw [ρ.mapDerivedCategory_app_singleFunctor_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ B) [F.Additive] (G : D ⥤ B) [G.Additive]

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory B]
  [EnoughInjectives C] [EnoughInjectives D] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
private theorem termwiseComparison_whiskerRight (α : F ⟶ T ⋙ G) (A : CochainComplex.Plus C) :
    α.mapCochainComplexPlus.app A ≫ (mapComplexPlusCompIso T G).inv.app A ≫
        G.mapCochainComplexPlus.map (ρ.mapCochainComplexPlus.app A) =
      (α ≫ Functor.whiskerRight ρ G).mapCochainComplexPlus.app A ≫
        (mapComplexPlusCompIso U G).inv.app A := by
  apply (CochainComplex.Plus.ι B).map_injective
  simp only [Functor.map_comp, mapComplexPlusCompIso, NatIso.ofComponents_inv_app,
    Functor.preimageIso_inv, Functor.map_preimage, Iso.app_inv]
  simp only [CochainComplex.Plus.ι, ObjectProperty.ι_map,
    NatTrans.mapCochainComplexPlus_app_hom, Functor.mapCochainComplexPlus_map_hom]
  ext n
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.refl_inv, NatTrans.id_app,
    Functor.mapHomologicalComplex_map_f, NatTrans.comp_app, Functor.whiskerRight_app]
  dsimp only [Functor.comp_obj]
  erw [Category.id_comp, Category.comp_id]

/-- Changing the exact source functor by a natural transformation commutes with deriving
the comparison. -/
theorem rightDerivedComparison_whiskerRight (α : F ⟶ T ⋙ G) :
    rightDerivedComparison T F G α ≫
        Functor.whiskerRight (mapDerivedPlusNatTrans ρ) G.rightDerivedFunctorPlus =
      rightDerivedComparison U F G (α ≫ Functor.whiskerRight ρ G) := by
  apply F.rightDerivedFunctorPlus.rightDerived_ext F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext A
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    rightDerivedComparison_fac_assoc, rightDerivedComparison_fac, comparisonUnit,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id, Category.assoc]
  change DerivedCategory.Plus.Q.map
    (α.mapCochainComplexPlus.app A ≫ (mapComplexPlusCompIso T G).inv.app A) ≫
      G.rightDerivedFunctorPlusUnit.app (T.mapCochainComplexPlus.obj A) ≫
        G.rightDerivedFunctorPlus.map ((mapDerivedPlusFactors T).inv.app A) ≫
        G.rightDerivedFunctorPlus.map ((mapDerivedPlusNatTrans ρ).app
          (DerivedCategory.Plus.Q.obj A)) =
    DerivedCategory.Plus.Q.map
      ((α ≫ Functor.whiskerRight ρ G).mapCochainComplexPlus.app A ≫
        (mapComplexPlusCompIso U G).inv.app A) ≫
      G.rightDerivedFunctorPlusUnit.app (U.mapCochainComplexPlus.obj A) ≫
        G.rightDerivedFunctorPlus.map ((mapDerivedPlusFactors U).inv.app A)
  rw [← G.rightDerivedFunctorPlus.map_comp, mapDerivedPlusNatTrans_app_Q_obj,
    Iso.inv_hom_id_app_assoc, G.rightDerivedFunctorPlus.map_comp]
  erw [← G.rightDerivedFunctorPlusUnit.naturality_assoc (ρ.mapCochainComplexPlus.app A)]
  simp only [Functor.comp_map, ← Functor.map_comp_assoc]
  simp only [Category.assoc, termwiseComparison_whiskerRight]

/-- The source change naturality law on degree-zero coefficient complexes. -/
theorem derivedComplexComparison_whiskerRight (α : F ⟶ T ⋙ G) :
    derivedComplexComparison T F G α ≫ Functor.whiskerRight ρ (DerivedPlus.derivedComplex G) =
      derivedComplexComparison U F G (α ≫ Functor.whiskerRight ρ G) := by
  apply NatTrans.ext
  funext A
  simp only [derivedComplexComparison, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Category.assoc, DerivedPlus.derivedComplex, Functor.comp_map]
  rw [← G.rightDerivedFunctorPlus.map_comp, ← mapDerivedPlusNatTrans_app_single_obj,
    G.rightDerivedFunctorPlus.map_comp]
  have h := congrArg (fun t => t.app ((DerivedCategory.Plus.singleFunctor C 0).obj A))
    (rightDerivedComparison_whiskerRight ρ F G α)
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc, Functor.comp_obj]
    using congrArg (fun t => t ≫
      G.rightDerivedFunctorPlus.map ((mapDerivedPlusSingleIso U 0).hom.app A)) h

end Langlands.Cohomology.DerivedPlusExactSource
