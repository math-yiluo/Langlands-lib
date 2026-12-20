import Langlands.Ngo.Support.CupSign
import Langlands.CategoryTheory.ShiftedEndUnitProof
import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ShiftUnitor

/-! # The Koszul rule for cup products -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.CategoryTheory Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupSign

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [(curriedTensor C).CommShift₂Int]

lemma cast_product (h : UnitorsCommShift C) {i j : ℤ}
    (x : ShiftedHom (𝟙_ C) (𝟙_ C) i) (y : ShiftedHom (𝟙_ C) (𝟙_ C) j)
    (k : ℤ) (hk : i + j = k) :
    shiftProduct x y ≫ eqToHom (by rw [hk]) = x.comp y ((add_comm j i).trans hk) := by
  subst k
  rw [eqToHom_refl, Category.comp_id, shiftProduct_eq h]
  rfl

lemma comp_comm (h : UnitorsCommShift C) {i j : ℤ}
    (x : ShiftedHom (𝟙_ C) (𝟙_ C) i) (y : ShiftedHom (𝟙_ C) (𝟙_ C) j) :
    y.comp x (add_comm i j) = (i * j).negOnePow • x.comp y rfl := by
  have hh := shiftProduct_comm h x y
  rw [cast_product h x y (j + i) (add_comm i j), shiftProduct_eq h] at hh
  exact hh

lemma reflect {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] [HasShift B ℤ]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Faithful] [F.Additive] [F.CommShift ℤ]
    {U : A} {i j : ℤ} (x : ShiftedHom U U i) (y : ShiftedHom U U j)
    (h : (y.map F).comp (x.map F) (add_comm i j) =
      (i * j).negOnePow • (x.map F).comp (y.map F) rfl) :
    y.comp x (add_comm i j) = (i * j).negOnePow • x.comp y rfl := by
  rw [← ShiftedHom.map_comp, ← ShiftedHom.map_comp, Units.smul_def] at h
  apply F.map_injective
  rw [Units.smul_def, Functor.map_zsmul, ← cancel_mono ((F.commShiftIso (j + i)).hom.app U),
    Preadditive.zsmul_comp]
  exact h

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

set_option maxHeartbeats 800000 in
lemma cup_comp {i j : ℤ} (x : cupGroup ℓ X i) (y : cupGroup ℓ X j) :
    y.comp x (add_comm i j) = (i * j).negOnePow • x.comp y rfl := by
  let F := (ProEtale.boundedConstructible (coeff ℓ X.left)).ι
  refine reflect F x y ?_
  have h := ProEtale.isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left
  let : MonoidalClosed (Modules ℓ X.left) :=
    @CategoryTheory.Mod.monoidalClosed _ _ _ _ _ _ _ _ _ h
  let : SymmetricCategory (Modules ℓ X.left) :=
    @CategoryTheory.Mod.symmetricCategory _ _ _ _ _ _ _ _ _ h
  let : Abelian.HasFunctorialFlatResolution (Modules ℓ X.left) :=
    @CategoryTheory.Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ _ _ h inferInstance
  have hu := DerivedCategory.unitorsCommShift (Modules ℓ X.left)
  exact comp_comm hu (i := i) (j := j) (x.map F) (y.map F)

lemma cup_comm {i j : ℤ} (x : cupGroup ℓ X i) (y : cupGroup ℓ X j) :
    ShiftedEnd.incl _ i x * ShiftedEnd.incl _ j y =
      (i * j).negOnePow • (ShiftedEnd.incl _ j y * ShiftedEnd.incl _ i x) := by
  rw [ShiftedEnd.incl_mul_comp x y (add_comm i j), ShiftedEnd.incl_mul,
    cup_comp, Units.smul_def, map_zsmul, Units.smul_def]

lemma two_cancel {F R : Type*} [Field F] [CharZero F] [Ring R] (f : F →+* R)
    (x : R) (h : x = -x) : x = 0 := by
  have hx : f 2 * x = 0 := by
    rw [map_ofNat, two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map f).mul_right_eq_zero.mp hx

end CupSign

theorem cupSign : CupSignStatement.{u} := by
  intro ℓ _ K _ _ _ X _ _ _ i x
  refine ⟨fun _ y => CupSign.cup_comm ℓ X x y, fun h => ?_⟩
  apply CupSign.two_cancel (cupScalar ℓ X)
  simpa only [Int.negOnePow_odd _ (h.mul h), Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul] using CupSign.cup_comm ℓ X x x

end Langlands.Ngo.Support
