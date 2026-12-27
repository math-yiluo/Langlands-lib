import Langlands.Ngo.Nonstandard.CapDerived
import WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective

/-! # The tensor unit in the cohomology pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory CategoryTheory.MonoidalCategory

namespace Langlands.Ngo.Nonstandard

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    (K : CochainComplex C ℤ) (m : ℤ)

namespace CapCycles
open HomologicalComplex

local notation "U" => 𝟙_ (CochainComplex C ℤ)

/-- The canonical class of the unit in degree zero. -/
def unitClass (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C] :
    𝟙_ C ⟶ (𝟙_ (CochainComplex C ℤ)).homology 0 :=
  (singleObjHomologySelfIso (.up ℤ) 0 (𝟙_ C)).inv

private theorem unit_π :
    (singleObjCyclesSelfIso (.up ℤ) 0 (𝟙_ C)).inv ≫ (U).homologyπ 0 = unitClass C :=
  singleObjCyclesSelfIso_inv_homologyπ _ _ _

private theorem unit_i :
    (singleObjCyclesSelfIso (.up ℤ) 0 (𝟙_ C)).inv ≫ (U).iCycles 0 =
      (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv :=
  singleObjCyclesSelfIso_inv_iCycles _ _ _

private theorem unit_cycles :
    (λ_ (K.cycles m)).inv ≫ ((singleObjCyclesSelfIso (.up ℤ) 0 (𝟙_ C)).inv ⊗ₘ 𝟙 (K.cycles m)) ≫
      cycles U K 0 m m (zero_add m) = cyclesMap (λ_ K).inv m := by
  have eq : (λ_ K).inv.f m = (λ_ (K.X m)).inv ≫
      (singleObjXSelf (.up ℤ) 0 (𝟙_ C)).inv ▷ K.X m ≫ ιTensorObj U K 0 m m (zero_add m) :=
    HomologicalComplex.leftUnitor'_inv K m
  apply (cancel_mono ((U ⊗ K).iCycles m)).mp
  rw [Category.assoc, Category.assoc, cycles_i, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, unit_i, leftUnitor_inv_comp_tensorHom_assoc, cyclesMap_i, eq]

@[reassoc]
theorem product_unit :
    (λ_ (K.homology m)).inv ≫ unitClass C ▷ K.homology m ≫ product U K 0 m m (zero_add m) =
      homologyMap (λ_ K).inv m := by
  apply (cancel_epi (K.homologyπ m)).mp
  rw [← leftUnitor_inv_comp_tensorHom_assoc, ← unit_π, ← Category.id_comp (K.homologyπ m),
    ← tensorHom_comp_tensorHom_assoc, product_π, reassoc_of% (unit_cycles K m),
    Category.id_comp, homologyπ_naturality]

end CapCycles

namespace CapDerived
open DerivedCategory Functor.LaxMonoidal

variable [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C]
local notation "H" => homologyFunctor C
local notation "U" => 𝟙_ (CochainComplex C ℤ)
local notation "D" => 𝟙_ (DerivedCategory C)

/-- The canonical class obtained by viewing the unit as a complex in degree zero. -/
def unitClass (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C] :
    𝟙_ C ⟶ (homologyFunctor C 0).obj (𝟙_ (DerivedCategory C)) :=
  homSingleToHomology (𝟙_ C) 0 _ (singleFunctorObjUnitIso C).hom

private theorem unit_inv : (singleFunctorObjUnitIso C).inv = ε Q := by
  change _ = (ε Qh ≫ Qh.map (ε (HomotopyCategory.quotient C (.up ℤ)))) ≫
    (quotientCompQhIso C).hom.app U
  simp only [singleFunctorObjUnitIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    asIso_hom, Functor.Monoidal.εIso_hom, Iso.app_inv, singleFunctorIsoCompQ, Iso.refl_inv,
    NatTrans.id_app]
  erw [Category.comp_id, Category.assoc]

private theorem unit_Q : unitClass C ≫ (H 0).map (ε Q) ≫ (homologyFunctorFactors C 0).hom.app U =
    CapCycles.unitClass C := by
  have eq : ((singleFunctorCompHomologyFunctorIso C 0).app (𝟙_ C)).hom =
      (homologyFunctorFactors C 0).hom.app U ≫ (HomologicalComplex.singleObjHomologySelfIso
        (.up ℤ) 0 (𝟙_ C)).hom := singleFunctorCompHomologyFunctorIso_hom_app _ _
  apply (cancel_epi ((singleFunctorCompHomologyFunctorIso C 0).app (𝟙_ C)).hom).mp
  rw [unitClass, homSingleToHomology, Category.assoc, Iso.hom_inv_id_assoc, ← unit_inv,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, (H 0).map_id]
  erw [Category.id_comp, eq, Category.assoc ((homologyFunctorFactors C 0).hom.app U),
    CapCycles.unitClass, Iso.hom_inv_id, Category.comp_id]

private theorem unit_comparison {A : DerivedCategory C} (g : A ⟶ Q.obj K) :
    (ε Q ⊗ₘ g) ≫ μ Q U K = (λ_ A).hom ≫ g ≫ Q.map (λ_ K).inv := by
  rw [← Iso.inv_comp_eq, leftUnitor_inv_comp_tensorHom_assoc, left_unitality_inv]

@[reassoc]
theorem product_unit (A : DerivedCategory C) :
    (λ_ ((H m).obj A)).inv ≫ unitClass C ▷ (H m).obj A ≫ product 0 m m (zero_add m) D A =
      (H m).map (λ_ A).inv := by
  let K := Q.objPreimage A
  let g : A ⟶ Q.obj K := (Q.objObjPreimageIso A).inv
  have : IsIso g := by dsimp [g]; infer_instance
  have : IsIso ((ε Q ⊗ₘ g) ≫ μ Q U K) := by rw [unit_comparison]; infer_instance
  apply (cancel_mono ((H m).map ((ε Q ⊗ₘ g) ≫ μ Q U K))).mp
  have e : (H m).map (Q.map (λ_ K).inv) = (homologyFunctorFactors C m).hom.app K ≫
      HomologicalComplex.homologyMap (λ_ K).inv m ≫ (homologyFunctorFactors C m).inv.app (U ⊗ K) := by
    erw [← homologyFunctorFactors_hom_naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  conv_rhs => rw [unit_comparison, ← Functor.map_comp, Iso.inv_hom_id_assoc, Functor.map_comp, e]
  rw [Category.assoc, Category.assoc, Functor.map_comp, computes, representative,
    tensorHom_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, unit_Q,
    leftUnitor_inv_comp_tensorHom_assoc, Category.assoc]
  erw [CapCycles.product_unit_assoc]

end CapDerived
end Langlands.Ngo.Nonstandard
