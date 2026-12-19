import Langlands.Geometry.DerivedChern
import Langlands.Geometry.ChernSourceProof
import Langlands.Geometry.RationalChernProof
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CounitFac

/-! # Functoriality of the Kummer class on the derived unit -/

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.SpTowerClasses
open scoped CategoryTheory.Obj

universe u v w

namespace Langlands.Geometry

open Perverse ProEtaleKummer

namespace DerivedChern

section Exact

open DerivedCategory

variable {C : Type v} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasDerivedCategory.{u + 1} C] [Abelian.HasFunctorialFlatResolution C]
  {D : Type w} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasDerivedCategory.{u + 1} D] [Abelian.HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

-- Compute the unit via the two successive localizations, as in NormalizedScalarUnitAdjunction.
private lemma unit_inv (C : Type v) [Category.{u + 1} C] [Abelian C]
    [IsGrothendieckAbelian.{u + 1} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [BraidedCategory C] [HasDerivedCategory.{u + 1} C]
    [Abelian.HasFunctorialFlatResolution C] : (singleFunctorObjUnitIso C).inv = 𝟙 _ := by
  have h₁ : Functor.LaxMonoidal.ε (Qh (C := C)) = 𝟙 _ := rfl
  have h₂ : Functor.LaxMonoidal.ε (HomotopyCategory.quotient C (.up ℤ)) = 𝟙 _ := rfl
  have h₃ : ∀ K, (quotientCompQhIso C).hom.app K = 𝟙 _ := fun _ ↦ rfl
  simp only [singleFunctorObjUnitIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Functor.Monoidal.εIso_hom, Iso.app_inv,
    h₁, h₂, h₃, singleFunctorIsoCompQ, Iso.refl_inv, NatTrans.id_app]
  erw [(Qh (C := C)).map_id, Category.comp_id, Category.comp_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma on_unit (m : F.obj (𝟙_ C) ⟶ 𝟙_ D) :
    F.leftDerivedFunctor.map (singleFunctorObjUnitIso C).inv ≫
        F.leftDerivedFunctorIsoMapDerivedCategory.hom.app ((singleFunctor C 0).obj (𝟙_ C)) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ C) ≫ (singleFunctor D 0).map m =
      (F.leftDerivedFunctorCounit.app (𝟙_ _) ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom F m)) ≫ (singleFunctorObjUnitIso D).inv := by
  let Z := (HomologicalComplex.single C (.up ℤ) 0).obj (𝟙_ C)
  have h := F.leftDerivedFunctorIsoMapDerivedCategory_hom_app_quotient_obj Z
  have hC : ∀ K, (quotientCompQhIso C).hom.app K = 𝟙 _ := fun _ ↦ rfl
  have hD : ∀ K, (quotientCompQhIso D).hom.app K = 𝟙 _ := fun _ ↦ rfl
  erw [hC, F.mapDerivedCategory.map_id, Category.id_comp, hD, Category.comp_id] at h
  erw [unit_inv C, unit_inv D, F.leftDerivedFunctor.map_id, Category.id_comp, Category.comp_id,
    ← h, Category.assoc _ (F.mapDerivedCategoryFactors.hom.app Z),
    Functor.mapHomotopyCategorySingleHom,
    Functor.mapHomotopyCategoryFactors_hom_app_eq_id, Category.id_comp]
  refine congrArg (F.leftDerivedFunctorIsoMapDerivedCategory.hom.app
    ((singleFunctor C 0).obj (𝟙_ C)) ≫ ·) ?_
  erw [← cancel_epi (F.mapDerivedCategoryFactors.inv.app Z), Iso.inv_hom_id_app_assoc]
  dsimp only [Z]
  erw [Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app_assoc]
  have hQ {K L : CochainComplex D ℤ} (f : K ⟶ L) :
      Qh.map ((HomotopyCategory.quotient D _).map f) = Q.map f := by
    have e := quotientCompQhIso_hom_naturality f
    erw [hD, Category.comp_id, hD, Category.id_comp] at e
    exact e
  erw [hQ, Q.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma transport [F.leftDerivedFunctor.CommShift ℤ]
    [NatTrans.CommShift F.leftDerivedFunctorIsoMapDerivedCategory.hom ℤ]
    {A B : C} {A' B' : D} (a : 𝟙_ C ⟶ A) (a' : 𝟙_ D ⟶ A')
    (m : F.obj (𝟙_ C) ⟶ 𝟙_ D) (p : F.obj A ⟶ A') (t : F.obj B ⟶ B')
    (ha : F.map a ≫ p = m ≫ a') (n : ℤ)
    (x : (singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦n⟧)
    (y : (singleFunctor D 0).obj A' ⟶ ((singleFunctor D 0).obj B')⟦n⟧)
    (hx : mapSingleArrow F n x ≫ ((singleFunctor D 0).map t)⟦n⟧' =
      (singleFunctor D 0).map p ≫ y) :
    F.leftDerivedFunctor.map ((singleFunctorObjUnitIso C).inv ≫ (singleFunctor C 0).map a ≫ x) ≫
      ((F.leftDerivedFunctor.commShiftIso n).hom.app ((singleFunctor C 0).obj B) ≫
        (F.leftDerivedFunctorIsoMapDerivedCategory.hom.app ((singleFunctor C 0).obj B) ≫
          (F.mapDerivedCategorySingleFunctor 0).hom.app B ≫ (singleFunctor D 0).map t)⟦n⟧') =
      (F.leftDerivedFunctorCounit.app (𝟙_ _) ≫ Qh.map (Functor.mapHomotopyCategorySingleHom F m)) ≫
        (singleFunctorObjUnitIso D).inv ≫ (singleFunctor D 0).map a' ≫ y := by
  have h := congrArg ((F.mapDerivedCategorySingleFunctor 0).hom.app A ≫ ·) hx
  simp only [mapSingleArrow, Category.assoc, Iso.hom_inv_id_app_assoc] at h
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [NatTrans.shift_app_comm_assoc, F.leftDerivedFunctorIsoMapDerivedCategory.hom.naturality_assoc,
    h, F.leftDerivedFunctorIsoMapDerivedCategory.hom.naturality_assoc]
  erw [(F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc a]
  dsimp only [CategoryTheory.Functor.comp_map]
  rw [← (singleFunctor D 0).map_comp_assoc, ha, (singleFunctor D 0).map_comp, Category.assoc]
  simpa only [Category.assoc] using congrArg (· ≫ (singleFunctor D 0).map a' ≫ y) (on_unit F m)

end Exact

attribute [local instance 100001] CondensedRing.monoidal_upperStar RationalChern.derived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable (ℓ : ℕ) [Fact ℓ.Prime]

local instance closedModules (X : Scheme.{u}) : MonoidalClosed (Modules ℓ X) := by
  have h := isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X
  exact @CategoryTheory.Mod.monoidalClosed _ _ _ _ _ _ _ _ _ h

local instance symmetricModules (X : Scheme.{u}) : SymmetricCategory (Modules ℓ X) := by
  have h := isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X
  exact @CategoryTheory.Mod.symmetricCategory _ _ _ _ _ _ _ _ _ h

local instance flatModules (X : Scheme.{u}) :
    Abelian.HasFunctorialFlatResolution (Modules ℓ X) := by
  have h := isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X
  exact @CategoryTheory.Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ _ _ h inferInstance

/-- The Kummer class on the derived unit is additive in the line bundle. -/
lemma additive (X : Scheme.{u}) (h : (sequence X ℓ).ShortExact) (L M : X.Pic) :
    chern ℓ X h (L * M) = chern ℓ X h L + chern ℓ X h M := by
  unfold chern
  erw [RationalChern.additive, Preadditive.comp_add, Preadditive.comp_add]

variable {k : Type u} [Field k] [NeZero (ℓ : k)] {X Y : Scheme.{u}} (g : X ⟶ Y)
  (f : Y ⟶ Spec (.of k))

/-- Left derived pullback carries the Kummer class on the derived unit of `Y` to that of the
pulled back line bundle on `X`, under the derived unit and shifted Tate comparisons. -/
lemma naturality (hX : (sequence X ℓ).ShortExact) (hY : (sequence Y ℓ).ShortExact) (L : Y.Pic) :
    (RationalChern.pull ℓ g).leftDerivedFunctor.map (chern ℓ Y hY L) ≫
        (upperStarShiftTateTwistDerivedIso ℓ g f 1 2).hom =
      (CondensedRing.leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ) g).hom ≫
        chern ℓ X hX (Scheme.Pic.map g L) := by
  let _ : NatTrans.CommShift (RationalChern.pull ℓ g).leftDerivedFunctorIsoMapDerivedCategory.hom ℤ :=
    CondensedRing.commShift_leftDerivedUpperStarIsoMapDerivedCategory_hom
      (Profinite.padicAlgClRingObj ℓ) g
  exact transport (RationalChern.pull ℓ g) (ChernSource.generator ℓ Y)
    (ChernSource.generator ℓ X) (ChernSource.pullUnit ℓ g).hom (RationalChern.pullSource ℓ g)
    (upperStarTateTwistIso ℓ g f 1).hom (ChernSource.naturality ℓ g) 2
    (RationalChern.chern ℓ Y hY L) (RationalChern.chern ℓ X hX (Scheme.Pic.map g L))
    (RationalChern.naturality ℓ g f hX hY L)

end DerivedChern

/-- The Kummer class on the derived unit is additive and compatible with derived pullback. -/
theorem derivedChern : DerivedChernStatement.{u} := by
  intro ℓ _
  exact ⟨DerivedChern.additive ℓ, fun _ _ _ _ _ g f => DerivedChern.naturality ℓ g f⟩

end Langlands.Geometry
