import Langlands.Ngo.Nonstandard.CapUnit
import Langlands.Ngo.Nonstandard.CapDerivedShift

/-! # The class of a shifted tensor unit -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory CategoryTheory.MonoidalCategory

namespace Langlands.Ngo.Nonstandard

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C)
    (a i i' : ℤ) (hi : a + i = i')

namespace CapCycles
open HomologicalComplex

local notation "S" => single C (ComplexShape.up ℤ)
local notation "F" => homologyFunctor C (ComplexShape.up ℤ) 0

private theorem component :
    (((CochainComplex.singleFunctors C).shiftIso a i i' hi).inv.app M).f i ≫
      (CochainComplex.shiftFunctorObjXIso ((S i').obj M) a i i' (by omega)).hom ≫
      (singleObjXSelf (.up ℤ) i' M).hom = (singleObjXSelf (.up ℤ) i M).hom := by
  dsimp [CochainComplex.singleFunctors, CochainComplex.shiftFunctorObjXIso,
    singleObjXSelf, singleObjXIsoOfEq, XIsoOfEq]
  simp only [eqToHom_trans]

/-- The cohomology shift acts by the identity in the distinguished degree
of a single complex, using its canonical coordinates. -/
theorem single_shift :
    homologyMap (((CochainComplex.singleFunctors C).shiftIso a i i' hi).inv.app M) i ≫
      ((F).shiftIso a i i' hi).hom.app ((S i').obj M) ≫
      (singleObjHomologySelfIso (.up ℤ) i' M).hom = (singleObjHomologySelfIso (.up ℤ) i M).hom := by
  apply (cancel_epi (((S i).obj M).homologyπ i)).mp
  erw [homologyπ_naturality_assoc, ← shiftCycles_π_assoc, homologyπ_singleObjHomologySelfIso_hom,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, singleObjCyclesSelfIso_hom,
    shiftCycles_i_assoc, cyclesMap_i_assoc, component]

end CapCycles

namespace CapDerived
open DerivedCategory

variable [HasDerivedCategory.{w} C]
local notation "H" => homologyFunctor C

private theorem single_Q : ((singleFunctors C).shiftIso a i i' hi).inv.app M =
    ShiftedHom.map (((CochainComplex.singleFunctors C).shiftIso a i i' hi).inv.app M) Q := by
  simp only [singleFunctors, SingleFunctors.postcomp_shiftIso_inv_app, ShiftedHom.map]

/-- Shifting a map out of a single complex is compatible with taking its cohomology class. -/
theorem single_shift :
    homSingleToHomology M i _ (((singleFunctors C).shiftIso a i i' hi).inv.app M) ≫
      ((H 0).shiftIso a i i' hi).hom.app ((singleFunctor C i').obj M) =
        ((singleFunctorCompHomologyFunctorIso C i').app M).inv := by
  apply (cancel_mono ((singleFunctorCompHomologyFunctorIso C i').app M).hom).mp
  apply (cancel_epi ((singleFunctorCompHomologyFunctorIso C i).app M).hom).mp
  rw [homSingleToHomology, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id]
  erw [Category.comp_id, single_Q]
  have e := shiftMap_homologyFunctor_map_Q
    (((CochainComplex.singleFunctors C).shiftIso a i i' hi).inv.app M) i i' hi
  rw [Functor.shiftMap, Functor.shiftMap] at e
  erw [← Category.assoc, e, Iso.app_hom, Iso.app_hom, singleFunctorCompHomologyFunctorIso_hom_app,
    singleFunctorCompHomologyFunctorIso_hom_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    Category.assoc, CapCycles.single_shift]
  rfl

variable [IsGrothendieckAbelian.{v} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [BraidedCategory C] [Abelian.HasFunctorialFlatResolution C]

local notation "D" => 𝟙_ (DerivedCategory C)

/-- The canonical source map from a copy of the unit in degree `i` to the unit shifted by `a`. -/
def singleUnit (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C] (a i : ℤ) (hi : a + i = 0) :
    (singleFunctor C i).obj (𝟙_ C) ⟶ (𝟙_ (DerivedCategory C))⟦a⟧ :=
  ((singleFunctors C).shiftIso a i 0 hi).inv.app (𝟙_ C) ≫ (singleFunctorObjUnitIso C).hom⟦a⟧'

variable (h0 : a + i = 0)

theorem singleUnit_class :
    homSingleToHomology (𝟙_ C) i _ (singleUnit C a i h0) ≫
      ((H 0).shiftIso a i 0 h0).hom.app D = unitClass C := by
  have e : (H i).map ((singleFunctorObjUnitIso C).hom⟦a⟧') ≫
      ((H 0).shiftIso a i 0 h0).hom.app D =
      ((H 0).shiftIso a i 0 h0).hom.app _ ≫ (H 0).map (singleFunctorObjUnitIso C).hom :=
    (H 0).shiftIso_hom_naturality a i 0 h0 (singleFunctorObjUnitIso C).hom
  rw [singleUnit, homSingleToHomology_comp, Category.assoc, e, ← Category.assoc, single_shift]
  rfl

/-- After moving the shift through the tensor, the class of the shifted unit acts by
insertion of the unit in the original degree. -/
theorem product_singleUnit (j n : ℤ) (h : i + j = n) (A : DerivedCategory C) :
    (λ_ ((H j).obj A)).inv ≫ homSingleToHomology (𝟙_ C) i _ (singleUnit C a i h0) ▷ (H j).obj A ≫
      product i j n h (D⟦a⟧) A ≫ (H n).map (shiftTensor a D A) ≫
      ((H 0).shiftIso a n j (by omega)).hom.app (D ⊗ A) = (H j).map (λ_ A).inv := by
  rw [product_shift a i 0 h0 j n j h (by omega), ← comp_whiskerRight_assoc,
    singleUnit_class, product_unit]

end CapDerived
end Langlands.Ngo.Nonstandard
