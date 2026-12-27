import Langlands.Ngo.Nonstandard.CapDerived
import Langlands.Ngo.Nonstandard.CapShift
import WeilConjectures.CategoryTheory.DerivedCategory.SixFunctors.NativeDerivedClosedTensorShifts

/-! # Derived compatibility with shifts of the acting input -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open CategoryTheory CategoryTheory.MonoidalCategory Functor.LaxMonoidal DerivedCategory

namespace Langlands.Ngo.Nonstandard.CapDerived

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [HasDerivedCategory.{w} C] [Abelian.HasFunctorialFlatResolution C]
    (a i i' : ℤ) (hi : a + i = i') (j n n' : ℤ) (h : i + j = n) (hn : a + n = n')

local notation "H" => homologyFunctor C
local notation "F" => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ)

/-- The derived first-variable shift constraint with tensor notation. -/
def shiftTensor (A B : DerivedCategory C) : A⟦a⟧ ⊗ B ⟶ (A ⊗ B)⟦a⟧ :=
  (((curriedTensor (DerivedCategory C)).flip.obj B).commShiftIso a).hom.app A

variable {A B A' B' : DerivedCategory C} (P K : CochainComplex C ℤ)

@[reassoc]
theorem shiftTensor_map (f : A ⟶ A') (g : B ⟶ B') :
    shiftTensor a A B ≫ (f ⊗ₘ g)⟦a⟧' = (f⟦a⟧' ⊗ₘ g) ≫ shiftTensor a A' B' := by
  have e₁ : shiftTensor a A B ≫ (f ▷ B)⟦a⟧' = f⟦a⟧' ▷ B ≫ shiftTensor a A' B :=
    (((curriedTensor (DerivedCategory C)).flip.obj B).commShiftIso_hom_naturality f a).symm
  have e₂ : shiftTensor a A' B ≫ (A' ◁ g)⟦a⟧' = A'⟦a⟧ ◁ g ≫ shiftTensor a A' B' := by
    have : NatTrans.CommShift ((curriedTensor (DerivedCategory C)).flip.map g) ℤ :=
      Functor.CommShift₂.commShift_flip_map (G := curriedTensor (DerivedCategory C)) (h := .int) g
    exact NatTrans.shift_app_comm ((curriedTensor (DerivedCategory C)).flip.map g) a A'
  rw [tensorHom_def, Functor.map_comp, ← Category.assoc, e₁, Category.assoc, e₂,
    tensorHom_def, Category.assoc]

private theorem shiftTensor_Q :
    μ Q (P⟦a⟧) K ≫ ShiftedHom.map (CapCycles.shiftTensor P a K) Q =
      (Q.commShiftIso a).hom.app P ▷ Q.obj K ≫ shiftTensor a (Q.obj P) (Q.obj K) ≫ (μ Q P K)⟦a⟧' := by
  rw [← tensorHom_id]
  exact (nativeDerivedClosedTensorShifts C).2.1 P K a

private theorem shiftTensor_model (f : A ⟶ Q.obj P) (g : B ⟶ Q.obj K) :
    shiftTensor a A B ≫ (f ⊗ₘ g)⟦a⟧' ≫ (μ Q P K)⟦a⟧' =
      ((f⟦a⟧' ≫ (Q.commShiftIso a).inv.app P) ⊗ₘ g) ≫ μ Q (P⟦a⟧) K ≫
        ShiftedHom.map (CapCycles.shiftTensor P a K) Q := by
  rw [shiftTensor_map_assoc, shiftTensor_Q, tensorHom_comp_whiskerRight_assoc,
    Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

omit [Abelian.HasFunctorialFlatResolution C] [IsGrothendieckAbelian.{v} C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C] in
private theorem shift_Q :
    (H i).map ((Q.commShiftIso a).hom.app P) ≫ ((H 0).shiftIso a i i' hi).hom.app (Q.obj P) =
      (homologyFunctorFactors C i).hom.app (P⟦a⟧) ≫ ((F 0).shiftIso a i i' hi).hom.app P ≫
        (homologyFunctorFactors C i').inv.app P := by
  have h := shiftMap_homologyFunctor_map_Q (L := P) (n := a) (𝟙 (P⟦a⟧)) i i' hi
  simp only [Functor.shiftMap, ShiftedHom.map, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

omit [Abelian.HasFunctorialFlatResolution C] in
private theorem representative_shift :
    representative i j n h (P⟦a⟧) K ≫ (H n).map (ShiftedHom.map (CapCycles.shiftTensor P a K) Q) ≫
      ((H 0).shiftIso a n n' hn).hom.app (Q.obj (P ⊗ K)) =
    ((H i).map ((Q.commShiftIso a).hom.app P) ≫
      ((H 0).shiftIso a i i' hi).hom.app (Q.obj P)) ▷ (H j).obj (Q.obj K) ≫
      representative i' j n' (by omega) P K := by
  have e : (H n).map (ShiftedHom.map (CapCycles.shiftTensor P a K) Q) ≫
      ((H 0).shiftIso a n n' hn).hom.app (Q.obj (P ⊗ K)) =
      (homologyFunctorFactors C n).hom.app (P⟦a⟧ ⊗ K) ≫
        HomologicalComplex.homologyMap (CapCycles.shiftTensor P a K) n ≫
        ((F 0).shiftIso a n n' hn).hom.app (P ⊗ K) ≫
        (homologyFunctorFactors C n').inv.app (P ⊗ K) := by
    have e' := shiftMap_homologyFunctor_map_Q (CapCycles.shiftTensor P a K) n n' hn
    rw [Functor.shiftMap, Functor.shiftMap, Category.assoc] at e'
    exact e'
  rw [e, shift_Q, representative, representative, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app_assoc, CapCycles.product_shift_assoc P a i i' hi K j n n' h hn]
  erw [tensorHom_comp_whiskerRight_assoc, whiskerRight_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

omit [Abelian.HasFunctorialFlatResolution C] [IsGrothendieckAbelian.{v} C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C] in
private theorem shift_natural (f : A ⟶ A') :
    (H i).map (f⟦a⟧') ≫ ((H 0).shiftIso a i i' hi).hom.app A' =
    ((H 0).shiftIso a i i' hi).hom.app A ≫ (H i').map f :=
  (H 0).shiftIso_hom_naturality a i i' hi f

omit [Abelian.HasFunctorialFlatResolution C] [IsGrothendieckAbelian.{v} C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C] in
private theorem shift_back (f : A ⟶ Q.obj P) :
    (H i).map (f⟦a⟧' ≫ (Q.commShiftIso a).inv.app P) ≫
      (H i).map ((Q.commShiftIso a).hom.app P) ≫ ((H 0).shiftIso a i i' hi).hom.app (Q.obj P) =
      ((H 0).shiftIso a i i' hi).hom.app A ≫ (H i').map f := by
  rw [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id, shift_natural]

/-- Shifting the acting input commutes with the derived cohomology pairing. -/
@[reassoc]
theorem product_shift (A B : DerivedCategory C) :
    product i j n h (A⟦a⟧) B ≫ (H n).map (shiftTensor a A B) ≫
      ((H 0).shiftIso a n n' hn).hom.app (A ⊗ B) =
    ((H 0).shiftIso a i i' hi).hom.app A ▷ (H j).obj B ≫ product i' j n' (by omega) A B := by
  apply CapDerived.ext n'
  intro P K f g
  rw [Category.assoc, Category.assoc, Category.assoc, computes i' j n' _ A B P K f g,
    ← Functor.map_comp (H n'), ← shift_natural a n n' hn, CategoryTheory.Functor.map_comp (CategoryTheory.shiftFunctor _ a),
    ← Functor.map_comp_assoc, shiftTensor_model, Functor.map_comp (H n), Functor.map_comp (H n),
    Category.assoc, Category.assoc, reassoc_of% (computes i j n h (A⟦a⟧) B (P⟦a⟧) K
      (f⟦a⟧' ≫ (Q.commShiftIso a).inv.app P) g),
    representative_shift a i i' hi j n n' h hn,
    tensorHom_comp_whiskerRight_assoc, shift_back, whiskerRight_comp_tensorHom_assoc]

end Langlands.Ngo.Nonstandard.CapDerived
