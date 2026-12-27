import Langlands.Ngo.Nonstandard.CapInsertion
import Langlands.Ngo.Nonstandard.DerivedGerms
import Langlands.Ngo.Support.LocalCapLift

/-! # Ordinary cohomology of lifted cap generators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

namespace derivedCap

section Inclusion
variable {C : Type*} [Category* C] [HasShift C ℤ]

private theorem shift_hom {B E : Type*} [Category* B] [HasShift B ℤ] [Category* E]
    (I : B ⥤ C) [I.CommShift ℤ] (F : C ⥤ E) [F.ShiftSequence ℤ] (k j n : ℤ)
    (h : k + j = n) (A : B) :
    ((I ⋙ F).shiftIso k j n h).hom.app A = (F.shift j).map ((I.commShiftIso k).hom.app A) ≫
      (F.shiftIso k j n h).hom.app (I.obj A) := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp, Category.id_comp]
  rfl

variable [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal] [P.IsStableUnderShift ℤ]
    (A : P.FullSubcategory) [((curriedTensor C).flip.obj A.obj).CommShift ℤ]

private theorem shift_inv (X : P.FullSubcategory) (k : ℤ) :
    P.ι.map ((((curriedTensor P.FullSubcategory).flip.obj A).commShiftIso k).inv.app X) =
      (P.ι.commShiftIso k).hom.app (X ⊗ A) ≫
      (((curriedTensor C).flip.obj A.obj).commShiftIso k).inv.app X.obj ≫
      (P.ι.commShiftIso k).inv.app X ▷ A.obj := by
  apply (cancel_epi (P.ι.map ((((curriedTensor P.FullSubcategory).flip.obj A).commShiftIso k).hom.app X))).mp
  rw [← P.ι.map_comp, Iso.hom_inv_id_app, P.ι.map_id,
    P.ι_map_commShiftIso_tensorRight_hom_app A k X]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    ← comp_whiskerRight, Iso.hom_inv_id_app, id_whiskerRight]
  rfl

private theorem source_map {B : P.FullSubcategory} (c : B ⊗ A ⟶ A)
    (a : (𝟙_ P.FullSubcategory)⟦(1 : ℤ)⟧ ⟶ B) :
    P.ι.map ((λ_ A).inv⟦(1 : ℤ)⟧' ≫
      (((curriedTensor P.FullSubcategory).flip.obj A).commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫
      a ▷ A ≫ c) =
    (P.ι.commShiftIso (1 : ℤ)).hom.app A ≫ (λ_ A.obj).inv⟦(1 : ℤ)⟧' ≫
      (((curriedTensor C).flip.obj A.obj).commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫
      ((P.ι.commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫ a.hom) ▷ A.obj ≫ c.hom := by
  rw [P.ι.map_comp, P.ι.map_comp, P.ι.map_comp, shift_inv]
  erw [Category.assoc, P.ι.commShiftIso_hom_naturality_assoc, comp_whiskerRight_assoc, Category.assoc]
  rfl

end Inclusion

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A : Db ℓ X} (c : H ⊗ A ⟶ A) (a : (𝟙_ (Db ℓ X))⟦(1 : ℤ)⟧ ⟶ H)

/-- The class of a lift, before evaluation at a geometric point. -/
def classMap : 𝟙_ (Modules ℓ X) ⟶ (ordinary ℓ X (-1)).obj H :=
  DerivedCategory.homSingleToHomology (𝟙_ (Modules ℓ X)) (-1) H.obj
    ((capSourceIso ℓ X).hom ≫ a.hom)

/-- Inserting this class in the ordinary cohomology pairing acts by the
cohomology map of the cap generator, with the target shift absorbed. -/
theorem classMap_action (m : ℤ) :
    (λ_ ((ordinary ℓ X m).obj A)).inv ≫ classMap a ▷ (ordinary ℓ X m).obj A ≫
      capCohomology c m =
    ((boundedConstructible (coeff ℓ X)).ι ⋙ DerivedCategory.homologyFunctor (Modules ℓ X) 0).shiftMap
      (capGenerator ℓ c a) m (m - 1) (by omega) := by
  let I := (boundedConstructible (coeff ℓ X)).ι
  let F := DerivedCategory.homologyFunctor (Modules ℓ X) 0
  let f := (I.commShiftIso (1 : ℤ)).inv.app (𝟙_ _) ≫ a.hom
  have ea : (capSourceIso ℓ X).hom ≫ a.hom =
      CapDerived.singleUnit (Modules ℓ X) 1 (-1) (by decide) ≫ f := by
    dsimp [capSourceIso, CapDerived.singleUnit, f, I]
    simp only [Category.assoc]
  apply (cancel_epi (((I ⋙ F).shiftIso 1 (m - 1) m (by omega)).hom.app A)).mp
  rw [classMap, ea, capGenerator, CapDerived.shift_adjoint, shift_hom, Category.assoc]
  have e := CapDerived.insert_eq 1 (-1) (by decide) m (m - 1) (by omega) c.hom f
  have q := source_map (boundedConstructible (coeff ℓ X)) A c a
  change _ = (F.shift (m - 1)).map (I.map _)
  erw [q, Functor.map_comp, e]
  rfl

/-- Stalk version using the shift convention of local cap lifts. -/
theorem classMap_stalk (x : X) (m : ℤ) :
    (fiber ℓ X x).map ((λ_ ((ordinary ℓ X m).obj A)).inv ≫
      classMap a ▷ (ordinary ℓ X m).obj A ≫ capCohomology c m) =
    (stalk ℓ X x m).map (capGenerator ℓ c a) ≫ (capStalkShift ℓ x m).hom.app A := by
  rw [classMap_action, Functor.shiftMap, shift_hom, Functor.map_comp]
  rfl

end derivedCap
end Langlands.Ngo.Nonstandard
