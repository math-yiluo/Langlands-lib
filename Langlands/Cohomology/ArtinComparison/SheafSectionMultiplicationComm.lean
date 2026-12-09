import Langlands.Cohomology.ArtinComparison.SheafSectionMultiplicationStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerConstraints
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafCoherence

/-! # Commutation of multiplication by sections of an invertible module -/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace Langlands.Cohomology.ArtinComparison

private theorem multiplication_comp_whiskerRight_comm {C : Type*} [Category C]
    [MonoidalCategory C] [BraidedCategory C] {F L : C}
    (v : F ⟶ F ⊗ (𝟙_ C)) (s t : (𝟙_ C) ⟶ L) (hL : (β_ L L).hom = 𝟙 _) :
    (v ≫ F ◁ s) ≫ (v ≫ F ◁ t) ▷ L = (v ≫ F ◁ t) ≫ (v ≫ F ◁ s) ▷ L := by
  have hst : t ⊗ₘ s = s ⊗ₘ t := by
    have h := BraidedCategory.braiding_naturality t s
    simpa [hL, braiding_tensorUnit_left, unitors_inv_equal] using h
  have h (g h : (𝟙_ C) ⟶ L) :
      (v ≫ F ◁ g) ≫ (v ≫ F ◁ h) ▷ L =
        v ≫ v ▷ (𝟙_ C) ≫ (α_ F (𝟙_ C) (𝟙_ C)).hom ≫
          F ◁ (h ⊗ₘ g) ≫ (α_ F L L).inv := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc v g, ← tensorHom_def' (F ◁ h) g, ← id_tensorHom F h,
      associator_conjugation, id_tensorHom]
  rw [h s t, h t s, hst]

private abbrev rightTensor (X : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheafRing X)) :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).flip.obj L

/-- Two sections of an invertible module give commuting multiplication maps under successive
tensoring on the right by that module. -/
def SheafSectionMultiplicationCommStatement : Prop :=
  ∀ (X : RingedSpace.{u, u}) (L F : SheafOfModules.{u} (structureSheafRing X)),
    Stacks.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property L →
    ∀ (s t : SheafOfModules.unit (structureSheafRing X) ⟶ L),
      sheafSectionMultiplication X s F ≫ (rightTensor X L).map (sheafSectionMultiplication X t F) =
        sheafSectionMultiplication X t F ≫ (rightTensor X L).map (sheafSectionMultiplication X s F)

set_option maxHeartbeats 6000000 in
theorem sheafSectionMultiplicationComm : SheafSectionMultiplicationCommStatement.{u} := by
  intro X L F hL s t
  let O := X.presheaf
  let hO := (structureSheafRing X).property
  let : Stacks.SheafOfModules.IsInvertible O hO L := hL
  let : MonoidalCategory (SheafOfModules.{u} (structureSheafRing X)) :=
    Stacks.SheafOfModules.Strict.monoidalCategory O hO
  let : BraidedCategory (SheafOfModules.{u} (structureSheafRing X)) :=
    Stacks.SheafOfModules.Strict.braidedCategory O hO
  have hb : (β_ L L).hom = 𝟙 _ := congrArg Iso.hom
    ((Stacks.SheafOfModules.braiding_eq_tensorSheafBraiding O hO L L).trans
      (Stacks.SheafOfModules.tensorSheafBraiding_self_eq_refl O hO L))
  let R : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u} :=
    ⟨O, X.IsSheaf⟩
  let v : F ⟶ F ⊗ (𝟙_ (SheafOfModules.{u} (structureSheafRing X))) :=
    (AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso X F).inv
  have hmul (g : SheafOfModules.unit (structureSheafRing X) ⟶ L) :
      sheafSectionMultiplication X g F = v ≫ F ◁ g := by
    have hg : ((Stacks.SheafOfModules.Tensor.sheafTensor R).obj F).map g = F ◁ g :=
      (Stacks.SheafOfModules.Tensor.sheafTensor_obj_map R F g).trans
        ((Stacks.SheafOfModules.tensorHom_eq_sheafify_map O hO (𝟙 F) g).symm.trans
          (id_tensorHom F g))
    exact congrArg (v ≫ ·) hg
  have hmap {A B : SheafOfModules.{u} (structureSheafRing X)} (g : A ⟶ B) :
      (rightTensor X L).map g = g ▷ L :=
    (Stacks.SheafOfModules.Tensor.sheafTensor_map_app R g L).trans
      ((Stacks.SheafOfModules.tensorHom_eq_sheafify_map O hO g (𝟙 L)).symm.trans
        (tensorHom_id g L))
  have hcomp (g h : SheafOfModules.unit (structureSheafRing X) ⟶ L) :
      sheafSectionMultiplication X g F ≫ (rightTensor X L).map (sheafSectionMultiplication X h F) =
        (v ≫ F ◁ g) ≫ (v ≫ F ◁ h) ▷ L :=
    congrArg₂ CategoryStruct.comp (hmul g)
      ((hmap (A := F) (B := F ⊗ L) (sheafSectionMultiplication X h F)).trans
        (congrArg (fun f : F ⟶ F ⊗ L => f ▷ L) (hmul h)))
  exact (hcomp s t).trans
    ((multiplication_comp_whiskerRight_comm v s t hb).trans (hcomp t s).symm)

end Langlands.Cohomology.ArtinComparison
