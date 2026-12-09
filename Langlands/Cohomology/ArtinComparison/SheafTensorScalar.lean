import Langlands.Cohomology.ArtinComparison.SheafOfModulesSmulEnd
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafWorldBridge
import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

/-! # Tensoring with global scalar multiplication -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace Langlands.Cohomology.ArtinComparison

private abbrev modulesOn {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :=
  SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)

private abbrev tensorOn {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} O

local notation "𝒯[" O "]" => tensorOn O

/-- Multiplication by a global scalar on a sheaf of modules over a commutative ring sheaf. -/
abbrev sheafGlobalSmulEnd {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (A : modulesOn O) (a : O.obj.obj (op ⊤)) : A ⟶ A :=
  smulEnd isTerminalTop.op (fun U r s => mul_comm (G := O.obj.obj U) r s) A a

/-- Multiplication by a global scalar on a module sheaf on a ringed space. -/
abbrev ringedSpaceSmulEnd (X : RingedSpace.{u, u}) (A : SheafOfModules.{u} (structureSheafRing X))
    (a : (structureSheafRing X).obj.obj (op ⊤)) : A ⟶ A :=
  sheafGlobalSmulEnd X.sheaf A a

/-- Tensoring in either variable carries a difference of morphisms with one scaled by a global
scalar to the corresponding difference of the tensor maps with the same scalar. -/
def SheafTensorScalarStatement : Prop :=
  ∀ (X : TopCat.{u}) (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (A B C : modulesOn O) (f g : B ⟶ C) (a : O.obj.obj (op ⊤)),
    let L := 𝒯[O].obj A
    let R := 𝒯[O].flip.obj A
    L.map (g - f ≫ sheafGlobalSmulEnd O C a) =
        L.map g - L.map f ≫ sheafGlobalSmulEnd O (L.obj C) a ∧
      R.map (g - f ≫ sheafGlobalSmulEnd O C a) =
        R.map g - R.map f ≫ sheafGlobalSmulEnd O (R.obj C) a

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem sheafTensorScalar : SheafTensorScalarStatement.{u} := by
  intro X O A B C f g a
  let r (U : (Opens X)ᵒᵖ) : (O.obj ⋙ forget₂ CommRingCat RingCat).obj U :=
    (Stacks.SheafOfModules.Tensor.ringSheaf O).obj.map (isTerminalTop.op.to U) a
  constructor
  · refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := O) fun U x y => ?_
    let z := (PresheafOfModules.tensorSheafUnit A B).app U (x ⊗ₜ y)
    have he (h : B ⟶ C) :
        ((𝒯[O].obj A).map h).val.app U z =
          (PresheafOfModules.tensorSheafUnit A C).app U (x ⊗ₜ h.val.app U y) := by
      have hi : (𝒯[O].map (𝟙 A)).app B = 𝟙 _ :=
        (congrArg (fun η => η.app B) (𝒯[O].map_id A)).trans (NatTrans.id_app _ _)
      have hc : (𝒯[O].map (𝟙 A)).app B ≫ (𝒯[O].obj A).map h = (𝒯[O].obj A).map h := by
        rw [hi, Category.id_comp]
      calc
        _ = _ := congrArg (fun k => k.val.app U z) hc.symm
        _ = _ := by
          dsimp only [z, tensorOn]
          simpa only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using!
            Stacks.TensorSheafWorld.tensorSheafBifunctor_map_val_app_tensorSheafUnit
              O A B (𝟙 A) h U x y
    change ((𝒯[O].obj A).map (g - f ≫ sheafGlobalSmulEnd O C a)).val.app U z =
      ((𝒯[O].obj A).map g).val.app U z - r U • ((𝒯[O].obj A).map f).val.app U z
    rw [he, he, he]
    change (PresheafOfModules.tensorSheafUnit A C).app U
        (x ⊗ₜ (g.val.app U y - r U • f.val.app U y)) = _
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_smul]
  · refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := O) fun U x y => ?_
    let z := (PresheafOfModules.tensorSheafUnit B A).app U (x ⊗ₜ y)
    have he (h : B ⟶ C) :
        ((𝒯[O].map h).app A).val.app U z =
          (PresheafOfModules.tensorSheafUnit C A).app U (h.val.app U x ⊗ₜ y) := by
      have hc : (𝒯[O].map h).app A ≫ (𝒯[O].obj C).map (𝟙 A) = (𝒯[O].map h).app A := by
        rw [(𝒯[O].obj C).map_id A, Category.comp_id]
      calc
        _ = _ := congrArg (fun k => k.val.app U z) hc.symm
        _ = _ := by
          dsimp only [z, tensorOn]
          simpa only [SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using!
            Stacks.TensorSheafWorld.tensorSheafBifunctor_map_val_app_tensorSheafUnit
              O B A h (𝟙 A) U x y
    change ((𝒯[O].map (g - f ≫ sheafGlobalSmulEnd O C a)).app A).val.app U z =
      ((𝒯[O].map g).app A).val.app U z - r U • ((𝒯[O].map f).app A).val.app U z
    rw [he, he, he]
    change (PresheafOfModules.tensorSheafUnit C A).app U
        ((g.val.app U x - r U • f.val.app U x) ⊗ₜ y) = _
    rw [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_sub, map_smul]

end Langlands.Cohomology.ArtinComparison
