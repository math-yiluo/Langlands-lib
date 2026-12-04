import Langlands.Tactic.GeneralizeUnchecked
import Langlands.Correspondence.Laumon.SpecializationConeExtendScalars
import Langlands.CategoryTheory.DerivedUnitConeMixed
import WeilConjectures.CategoryTheory.Adjunction.MateCube
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsFreeDescent

/-!
# Compatibility of specialization cone exchanges with coefficient change
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Pretriangulated
open CategoryTheory.Functor
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.DerivedCone

private theorem inverse_cube {C : Type*} [Category* C] {A B D E F G : C}
    (e₀ : A ≅ B) (e₁ : B ≅ D) (e₂ : E ≅ F) (e₃ : F ≅ G) (x : A ⟶ E) (y : D ⟶ G)
    (h : x ≫ e₂.hom ≫ e₃.hom = e₀.hom ≫ e₁.hom ≫ y) :
    y ≫ e₃.inv ≫ e₂.inv = e₁.inv ≫ e₀.inv ≫ x := by
  calc
    _ = e₁.inv ≫ e₀.inv ≫ (e₀.hom ≫ e₁.hom ≫ y) ≫ e₃.inv ≫ e₂.inv := by
      simp [Category.assoc]
    _ = _ := by rw [← h]; simp [Category.assoc]

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {Q : D ⥤ C} (s : L ⊣ R) (t : P ⊣ Q)
  {F : A ⥤ C} {F' : B ⥤ D} {GT : A ⥤ A} {GT' : B ⥤ B} {GS : C ⥤ C} {GS' : D ⥤ D}
  (E : F ⋙ GS ⟶ GT ⋙ F) (E' : F' ⋙ GS' ⟶ GT' ⋙ F')
  (β : F' ⋙ Q ≅ R ⋙ F) (uT : GT' ⋙ R ≅ R ⋙ GT) (uS : GS' ⋙ Q ≅ Q ⋙ GS)
  (vT : GT ⋙ L ⟶ L ⋙ GT') (vS : GS ⋙ P ⟶ P ⋙ GS')

/-- Transpose the mixed square for restriction after inverting its three commutation
isomorphisms. -/
theorem inverseMate_mixed_app
    (hT : mateEquiv s s vT = uT.inv) (hS : mateEquiv t t vS = uS.inv)
    (h : ∀ Y, Q.map (E'.app Y) ≫ β.hom.app (GT'.obj Y) ≫ F.map (uT.hom.app Y) =
      uS.hom.app (F'.obj Y) ≫ GS.map (β.hom.app Y) ≫ E.app (R.obj Y)) (X : A) :
    P.map (E.app X) ≫ ((mateEquiv s t).symm β.inv).app (GT.obj X) ≫ F'.map (vT.app X) =
      vS.app (F.obj X) ≫ GS'.map (((mateEquiv s t).symm β.inv).app X) ≫ E'.app (L.obj X) := by
  apply mateEquiv_app_cube_converse s s t t vT vS ((mateEquiv s t).symm β.inv)
    ((mateEquiv s t).symm β.inv) E E' _ X
  intro Y
  rw [hT, hS, Equiv.apply_symm_apply]
  exact inverse_cube (uS.app (F'.obj Y)) (GS.mapIso (β.app Y)) (β.app (GT'.obj Y))
    (F.mapIso (uT.app Y)) (Q.map (E'.app Y)) (E.app (R.obj Y)) (h Y)

end Mate

end Langlands.DerivedCone

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing Langlands.DerivedCone

local instance coefficientPullbackSymmetricCategory (Z : Scheme.{u}) :
    SymmetricCategory (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) :=
  proEtSheafSymmetricCategory Z

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) {gT : T ⟶ T} {gS : S ⟶ S} {gG : G ⟶ G}
  [IsIso gT] (sqi : CommSq i gS gT i) (sqj : CommSq gG j j gT)

set_option maxHeartbeats 1000000 in
/-- The arithmetic exchange computed on arbitrary complexes has the same value as the
exchange computed on K-injective complexes. -/
theorem genExchangeWithUnit_eq (Λ₀ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ₀] [IsCommMonObj Λ₀] :
    derivedConeTriangleExchangeWithUnit (genUnit Λ₀ i j) (genUnit Λ₀ i j)
      ((gT)^*⟦Λ₀⟧) ((gS)^*⟦Λ₀⟧) (upperStarSquareComparison Λ₀ sqi).hom
      (unitExchangeSnd (upperStarLowerStarAdjunction Λ₀ j) (upperStarLowerStarAdjunction Λ₀ j)
        (upperStarSquareComparison Λ₀ sqi).hom (upperStarSquareComparison Λ₀ sqj))
      (unitExchange_comm _ _ _ _) (upperStarQIso Λ₀ gT) (upperStarQIso Λ₀ gS) =
      genExchange Λ₀ i j sqi sqj :=
  derivedConeTriangleExchangeWithUnit_eq (genUnit Λ₀ i j) (genUnit Λ₀ i j)
    ((gT)^*⟦Λ₀⟧) ((gS)^*⟦Λ₀⟧) (upperStarSquareComparison Λ₀ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ₀ j) (upperStarLowerStarAdjunction Λ₀ j)
      (upperStarSquareComparison Λ₀ sqi).hom (upperStarSquareComparison Λ₀ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ₀ gT) (upperStarQIso Λ₀ gS)

private theorem move_across_mapped_iso {A B : Type*} [Category* A] [Category* B]
    (P : A ⥤ B) {U V : A} (e : U ≅ V) {X Y Z W : B} (d : X ≅ Y)
    {p : Y ⟶ Z} {q : Z ⟶ P.obj V} {r : X ⟶ W} {s : W ⟶ P.obj U}
    (h : d.hom ≫ p ≫ q = r ≫ s ≫ P.map e.hom) :
    d.inv ≫ r ≫ s = p ≫ q ≫ P.map e.inv := by
  rw [← cancel_epi d.hom, Iso.hom_inv_id_assoc, reassoc_of% h]
  rw [← P.map_comp, e.hom_inv_id, P.map_id, Category.comp_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem restrictionUpperStarIso_hom_on_composites {U : Scheme.{u}} (p : U ⟶ U)
    (K : CochainComplex (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj Λ' U)) ℤ) :
    (restrictionUpperStarIso a p).hom.app (DerivedCategory.Q.obj K) ≫
        L((p)^*⟦Λ⟧).map ((Mod.comap (coefficientMap a U)).mapDerivedCategoryFactors.hom.app K) ≫
        (upperStarQIso Λ p).hom.app
          (((Mod.comap (coefficientMap a U)).mapHomologicalComplex (.up ℤ)).obj K) =
      D(Mod.comap (coefficientMap a U)).map ((upperStarQIso Λ' p).hom.app K) ≫
        (Mod.comap (coefficientMap a U)).mapDerivedCategoryFactors.hom.app
          ((((p)^*⟦Λ'⟧).mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (comapUpperStarIso a p).hom (.up ℤ)).app K) :=
  fstRealization_restrictionUpperStarIso a p K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
private theorem specializationConeRestrictionWithUnit_eq :
    derivedConeTriangleExchangeWithUnit (genUnit Λ' i j) (genUnit Λ i j)
      (Mod.comap (coefficientMap a T)) (Mod.comap (coefficientMap a S))
      (comapUpperStarIso a i).hom (restrictionSpecializationSnd a i j) (unitExchange_comm _ _ _ _)
      (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
      (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors =
    specializationConeRestriction a i j := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
/-- The restriction isomorphism on the specialization cones intertwines the exchanges of
pullback along a compatible automorphism. -/
theorem specializationConeRestriction_mixed_hom₃
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ' T))) :
    D(Mod.comap (coefficientMap a S)).map ((genExchange Λ' i j sqi sqj).app K).hom₃ ≫
      ((specializationConeRestriction a i j).app (L((gT)^*⟦Λ'⟧).obj K)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ i j)).map ((restrictionUpperStarIso a gT).hom.app K)).hom₃ =
    (restrictionUpperStarIso a gS).hom.app ((derivedConeTriangle (genUnit Λ' i j)).obj K).obj₃ ≫
      L((gS)^*⟦Λ⟧).map ((specializationConeRestriction a i j).app K).hom₃ ≫
      ((genExchange Λ i j sqi sqj).app (D(Mod.comap (coefficientMap a T)).obj K)).hom₃ := by
  refine derivedUnitCone_mixed_hom₃
    (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ' j)
    ((gT)^*⟦Λ⟧) ((gS)^*⟦Λ⟧) ((gG)^*⟦Λ⟧)
    ((gT)^*⟦Λ'⟧) ((gS)^*⟦Λ'⟧) ((gG)^*⟦Λ'⟧)
    (Mod.comap (coefficientMap a T)) (Mod.comap (coefficientMap a S)) (Mod.comap (coefficientMap a G))
    (upperStarSquareComparison Λ sqi) (upperStarSquareComparison Λ' sqi) (comapUpperStarIso a i)
    (upperStarSquareComparison Λ sqj) (upperStarSquareComparison Λ' sqj) (comapUpperStarIso a j).symm
    (comapUpperStarIso a gT) (comapUpperStarIso a gS) (comapUpperStarIso a gG)
    (upperStarQIso Λ gT) (upperStarQIso Λ gS) (upperStarQIso Λ' gT) (upperStarQIso Λ' gS)
    (Mod.comap (coefficientMap a T)).mapDerivedCategoryFactors
    (Mod.comap (coefficientMap a S)).mapDerivedCategoryFactors
    (restrictionUpperStarIso a gT).hom (restrictionUpperStarIso a gS).hom
    ?_ ?_
    (restrictionUpperStarIso_hom_on_composites a gT) (restrictionUpperStarIso_hom_on_composites a gS)
    (genExchange Λ i j sqi sqj) (genExchange Λ' i j sqi sqj) (specializationConeRestriction a i j)
    (genExchangeWithUnit_eq i j sqi sqj Λ) (genExchangeWithUnit_eq i j sqi sqj Λ')
    (specializationConeRestrictionWithUnit_eq a i j) K
  · intro M
    have hw := comapUpperStarIso_comp_upperStarSquareComparison a sqi M
    revert hw
    generalize_unchecked special := comapUpperStarIso a i
    generalize_unchecked total := comapUpperStarIso a gT
    generalize_unchecked fibre := comapUpperStarIso a gS
    generalize_unchecked oldSquare := upperStarSquareComparison Λ sqi
    generalize_unchecked newSquare := upperStarSquareComparison Λ' sqi
    exact id (fun _ _ _ _ _ hw => hw.symm)
  · intro M
    have hw := comapUpperStarIso_comp_upperStarSquareComparison a sqj M
    revert hw
    generalize_unchecked generic := comapUpperStarIso a j
    generalize_unchecked total := comapUpperStarIso a gT
    generalize_unchecked fibre := comapUpperStarIso a gG
    generalize_unchecked oldSquare := upperStarSquareComparison Λ sqj
    generalize_unchecked newSquare := upperStarSquareComparison Λ' sqj
    exact id (fun _ _ _ _ generic hw => move_across_mapped_iso ((gG)^*⟦Λ⟧)
      (generic.app M) (generic.app ((gT)^*⟦Λ'⟧.obj M)) hw)

variable [WeaklyEtale j]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The derived extension comparison on third vertices intertwines the exchanges of geometric
pullback, with the pullback isomorphisms for the total and special schemes. -/
theorem specializationConeExtendScalars_mixed_hom₃
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    (L(Mod.extendScalars (coefficientMap a S))).map ((genExchange Λ i j sqi sqj).app K).hom₃ ≫
      ((specializationConeExtendScalars a i j).app (L((gT)^*⟦Λ⟧).obj K)).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ' i j)).map ((derivedUpperStarExtendScalarsIso a gT).hom.app K)).hom₃ =
    (derivedUpperStarExtendScalarsIso a gS).hom.app ((derivedConeTriangle (genUnit Λ i j)).obj K).obj₃ ≫
      L((gS)^*⟦Λ'⟧).map ((specializationConeExtendScalars a i j).app K).hom₃ ≫
      ((genExchange Λ' i j sqi sqj).app ((L(Mod.extendScalars (coefficientMap a T))).obj K)).hom₃ := by
  let F := derivedConeTriangle (genUnit Λ i j) ⋙ Triangle.π₃
  let F' := derivedConeTriangle (genUnit Λ' i j) ⋙ Triangle.π₃
  let E : F ⋙ L((gS)^*⟦Λ⟧) ⟶ L((gT)^*⟦Λ⟧) ⋙ F :=
    whiskerRight (genExchange Λ i j sqi sqj) Triangle.π₃
  let E' : F' ⋙ L((gS)^*⟦Λ'⟧) ⟶ L((gT)^*⟦Λ'⟧) ⋙ F' :=
    whiskerRight (genExchange Λ' i j sqi sqj) Triangle.π₃
  let β : F' ⋙ D(Mod.comap (coefficientMap a S)) ≅ D(Mod.comap (coefficientMap a T)) ⋙ F :=
    isoWhiskerRight (specializationConeRestrictionIso a i j) Triangle.π₃
  have hT := mateEquiv_derivedUpperStarExtendScalarsIso_hom a gT
  have hS := mateEquiv_derivedUpperStarExtendScalarsIso_hom a gS
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a gT), ← restrictionUpperStarIso_eq] at hT
  rw [← Iso.symm_inv (derivedComapLeftDerivedUpperStarIso a gS), ← restrictionUpperStarIso_eq] at hS
  have hc := inverseMate_mixed_app (coefficientAdjunction a T) (coefficientAdjunction a S)
    E E' β (restrictionUpperStarIso a gT) (restrictionUpperStarIso a gS)
    (derivedUpperStarExtendScalarsIso a gT).hom (derivedUpperStarExtendScalarsIso a gS).hom
    hT hS (specializationConeRestriction_mixed_hom₃ a i j sqi sqj) K
  have hmap (U : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
      ((specializationConeExtendScalars a i j).app U).hom₃ =
        ((mateEquiv (coefficientAdjunction a T) (coefficientAdjunction a S)).symm β.inv).app U :=
    triangleMate_hom₃ (coefficientAdjunction a T) (coefficientAdjunction a S)
      (specializationConeRestrictionIso a i j).inv U
  have h₁ := hmap K
  have h₂ := hmap (L((gT)^*⟦Λ⟧).obj K)
  rw [← h₁, ← h₂] at hc
  exact hc

end Langlands.Henniart.Laumon
