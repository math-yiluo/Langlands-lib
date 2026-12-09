import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections
import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.StalkCriterion

/-! # Multiplication by a section on a stalk -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules.KFlatStalkCriterion
open scoped TensorProduct

universe u

namespace Langlands.Cohomology.ArtinComparison

private abbrev sectionTensor (X : RingedSpace.{u, u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})

private abbrev sectionStalkRing (X : RingedSpace.{u, u}) (x : X.carrier) : RingCat.{u} :=
  TopCat.Presheaf.stalk (structureSheafRing X).obj x

local notation "𝒪[" X "]" => structureSheafRing X
local notation "𝟙ₘ[" X "]" => SheafOfModules.unit (𝒪[X])
local notation "St[" X ", " x "]" => AlgebraicGeometry.SheafOfModules.stalkFunctor (𝒪[X]) x
local notation "R[" X ", " x "]" => sectionStalkRing X x

/-- Multiplication by a section of a module tensors the corresponding map with the input module. -/
def sheafSectionMultiplication (X : RingedSpace.{u, u}) {L : SheafOfModules.{u} (𝒪[X])}
    (s : (𝟙ₘ[X]) ⟶ L) (F : SheafOfModules.{u} (𝒪[X])) :
    F ⟶ ((sectionTensor X).obj F).obj L :=
  (AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso X F).inv ≫
    ((sectionTensor X).obj F).map s

/-- The coefficient of the section in a chosen trivialization of the stalk of its line. -/
def sheafSectionStalkScalar (X : RingedSpace.{u, u}) (x : X.carrier)
    {L : SheafOfModules.{u} (𝒪[X])} (s : (𝟙ₘ[X]) ⟶ L)
    (e : ((St[X, x]).obj L : Type u) ≃ₗ[R[X, x]] (R[X, x] : Type u)) : (R[X, x] : Type u) :=
  e ((St[X, x]).map s ((LocallyFreeRank.unitStalkLEquiv (𝒪[X]).obj x).symm 1))

/-- In a trivialization of the line at a point, the stalk map of multiplication by a section
is scalar multiplication in suitable coordinates on its source and target. -/
def SheafSectionMultiplicationStalkStatement : Prop :=
  ∀ (X : RingedSpace.{u, u}) (x : X.carrier) (L F : SheafOfModules.{u} (𝒪[X]))
    (s : (𝟙ₘ[X]) ⟶ L) (e : ((St[X, x]).obj L : Type u) ≃ₗ[R[X, x]] (R[X, x] : Type u)),
    ∃ (e₀ : (St[X, x]).obj F ≅ (St[X, x]).obj F)
      (e₁ : (St[X, x]).obj (((sectionTensor X).obj F).obj L) ≅ (St[X, x]).obj F),
      ∀ m : (St[X, x]).obj F,
        e₁.hom ((St[X, x]).map (sheafSectionMultiplication X s F) m) =
          sheafSectionStalkScalar X x s e • e₀.hom m

set_option backward.isDefEq.respectTransparency false in
theorem sheafSectionMultiplicationStalk : SheafSectionMultiplicationStalkStatement.{u} := by
  intro X x L F s e
  let r := R[X, x]
  let A := St[X, x]
  let M := A.obj F
  let U := 𝟙ₘ[X]
  let u := LocallyFreeRank.unitStalkLEquiv (𝒪[X]).obj x
  let a := sheafSectionStalkScalar X x s e
  let v := AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso X F
  let C := (sectionTensor X).obj F
  let _ : CommRing (r : Type u) := StacksDraft.StalkTensor.commRing_stalk_ringSheaf
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}) x
  let coordinate {G : SheafOfModules.{u} (𝒪[X])} (b : (A.obj G : Type u) ≃ₗ[r] (r : Type u)) :
      A.obj (C.obj G) ≅ M :=
    LinearEquiv.toModuleIso (stalkTensorLinearEquiv X x F G ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl r M) b ≪≫ₗ TensorProduct.rid r M)
  let e₀ := A.mapIso v.symm ≪≫ coordinate u
  let e₁ := coordinate e
  refine ⟨e₀, e₁, fun m => ?_⟩
  let z : A.obj (C.obj U) := A.map v.inv m
  let w : M ⊗[(r : Type u)] (A.obj U : Type u) := stalkTensorLinearEquiv X x F U z
  have hw := CategoryTheory.congr_fun (stalkTensorIso_naturality_right X x F s) z
  change stalkTensorLinearEquiv X x F L (A.map (C.map s) z) =
    TensorProduct.map LinearMap.id (A.map s).hom w at hw
  change (TensorProduct.rid r M) (TensorProduct.congr (LinearEquiv.refl r M) e
    (stalkTensorLinearEquiv X x F L ((A.map (v.inv ≫ C.map s)) m))) =
    a • (TensorProduct.rid r M) (TensorProduct.congr (LinearEquiv.refl r M) u w)
  rw [Functor.map_comp]
  change (TensorProduct.rid r M) (TensorProduct.congr (LinearEquiv.refl r M) e
    (stalkTensorLinearEquiv X x F L (A.map (C.map s) z))) = _
  rw [hw]
  have hs (b : A.obj U) : e (A.map s b) = a * u b := by
    have hb : u b • u.symm (1 : r) = b := by
      apply u.injective
      simp
    calc
      e (A.map s b) = e (A.map s (u b • u.symm 1)) := by rw [hb]
      _ = a * u b := by
        rw [map_smul (A.map s).hom, map_smul]
        exact mul_comm _ _
  refine TensorProduct.inductionOn w (fun m b => ?_) (fun t t' ht ht' => ?_)
  · rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    change (TensorProduct.rid r M) (m ⊗ₜ[r] e (A.map s b)) =
      a • (TensorProduct.rid r M) (m ⊗ₜ[r] u b)
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, hs, mul_smul]
  · simp only [map_add, ht, ht', smul_add]

end Langlands.Cohomology.ArtinComparison
