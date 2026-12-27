import Langlands.Ngo.Nonstandard.CapSingle

/-! # Inserting a lifted class in a derived action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory CategoryTheory.MonoidalCategory DerivedCategory

namespace Langlands.Ngo.Nonstandard.CapDerived

/-- Computing a map out of a shifted source in cohomology is equivalent to
computing its adjoint with the shift on the target. -/
theorem shift_adjoint {B E : Type*} [Category B] [Category E] [HasShift B ℤ]
    (F : B ⥤ E) [F.ShiftSequence ℤ] {X Y : B} (a j n : ℤ) (h : -a + j = n)
    (g : X⟦a⟧ ⟶ Y) :
    (F.shiftIso a n j (by omega)).hom.app X ≫
      F.shiftMap ((shiftEquiv B a).toAdjunction.homEquiv X Y g) j n h = (F.shift n).map g := by
  let e := (shiftEquiv B a).toAdjunction.homEquiv X Y
  rw [F.shiftIso_hom_app_comp_shiftMap_of_add_eq_zero (e g) a (add_neg_cancel a) j n h]
  exact congrArg (F.shift n).map (e.symm_apply_apply g)

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C]
    {B A : DerivedCategory C} (a i : ℤ) (hi : a + i = 0) (j n : ℤ) (h : i + j = n)

local notation "H" => homologyFunctor C
local notation "D" => 𝟙_ (DerivedCategory C)

/-- The cohomology operation obtained by inserting the class of `f` into `c`. -/
def insert (c : B ⊗ A ⟶ A) (f : D⟦a⟧ ⟶ B) : (H j).obj A ⟶ (H n).obj A :=
  (λ_ ((H j).obj A)).inv ≫ homSingleToHomology (𝟙_ C) i _ (singleUnit C a i hi ≫ f) ▷ (H j).obj A ≫
    product i j n h B A ≫ (H n).map c

private theorem unitor_shift (A : DerivedCategory C) :
    ((H 0).shiftIso a n j (by omega)).hom.app A ≫ (λ_ ((H j).obj A)).inv ≫
      homSingleToHomology (𝟙_ C) i _ (singleUnit C a i hi) ▷ (H j).obj A ≫
      product i j n h (D⟦a⟧) A =
    (H n).map ((λ_ A).inv⟦a⟧') ≫ (H n).map ((((curriedTensor (DerivedCategory C)).flip.obj A).commShiftIso a).inv.app D) := by
  have e : (H n).map ((λ_ A).inv⟦a⟧') ≫ ((H 0).shiftIso a n j (by omega)).hom.app (D ⊗ A) =
      ((H 0).shiftIso a n j (by omega)).hom.app A ≫ (H j).map (λ_ A).inv :=
    (H 0).shiftIso_hom_naturality a n j (by omega) (λ_ A).inv
  apply (cancel_mono ((H n).map ((((curriedTensor (DerivedCategory C)).flip.obj A).commShiftIso a).hom.app D))).mp
  apply (cancel_mono (((H 0).shiftIso a n j (by omega)).hom.app (D ⊗ A))).mp
  simp only [Category.assoc]
  erw [product_singleUnit a i 0 hi hi j n h A, ← Functor.map_comp_assoc (H n)
    ((((curriedTensor (DerivedCategory C)).flip.obj A).commShiftIso a).inv.app D),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, e]

/-- The inserted class acts by the ordinary map of the action with shifted source,
after the canonical reindexing of cohomology. -/
theorem insert_eq (c : B ⊗ A ⟶ A) (f : D⟦a⟧ ⟶ B) :
    ((H 0).shiftIso a n j (by omega)).hom.app A ≫ insert a i hi j n h c f =
      (H n).map ((λ_ A).inv⟦a⟧' ≫ (((curriedTensor (DerivedCategory C)).flip.obj A).commShiftIso a).inv.app D ≫ f ▷ A ≫ c) := by
  have e : (H i).map f ▷ (H j).obj A ≫ product i j n h B A =
      product i j n h (D⟦a⟧) A ≫ (H n).map (f ▷ A) := by
    have q := product_map i j n h f (𝟙 A)
    erw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at q
    exact q
  rw [insert, homSingleToHomology_comp, comp_whiskerRight_assoc, reassoc_of% e,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simpa only [Category.assoc] using congrArg (· ≫ (H n).map (f ▷ A) ≫ (H n).map c)
    (unitor_shift a i hi j n h A)

end Langlands.Ngo.Nonstandard.CapDerived
