import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticKernelCokernel
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistIteration
import Mathlib.CategoryTheory.Whiskering

/-! # The kernel of a hyperplane transition quotient on a stalk -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.SheafOfModules.KFlatStalkCriterion
open scoped TensorProduct

universe u

namespace Langlands.Cohomology.ArtinComparison

private abbrev rightTensor (X : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheafRing X)) :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).flip.obj L

private abbrev stalkScalars (X : RingedSpace.{u, u}) (x : X.carrier) :=
  TopCat.Presheaf.stalk (structureSheafRing X).obj x

local notation "St[" X ", " x "]" => SheafOfModules.stalkFunctor (structureSheafRing X) x
local notation "R[" X ", " x "]" => stalkScalars X x

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Trivializing the stalk of the right tensor factor identifies the stalk functor after
tensoring with the original stalk functor. -/
def sheafRightTensorStalkIso (X : RingedSpace.{u, u}) (x : X.carrier)
    {L : SheafOfModules.{u} (structureSheafRing X)}
    (e : (St[X, x].obj L : Type u) ≃ₗ[R[X, x]] (R[X, x] : Type u)) :
    rightTensor X L ⋙ St[X, x] ≅ St[X, x] := by
  let r := R[X, x]
  let A := St[X, x]
  let _ : CommRing (r : Type u) := StacksDraft.StalkTensor.commRing_stalk_ringSheaf
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}) x
  let coordinate (F : SheafOfModules.{u} (structureSheafRing X)) :
      (A.obj ((rightTensor X L).obj F) : Type u) ≃ₗ[r] (A.obj F : Type u) :=
    stalkTensorLinearEquiv X x F L ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl r (A.obj F)) e ≪≫ₗ TensorProduct.rid r (A.obj F)
  refine NatIso.ofComponents (fun F => (coordinate F).toModuleIso) (fun {F G} f => ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let w : (A.obj F : Type u) ⊗[(r : Type u)] (A.obj L : Type u) :=
    stalkTensorLinearEquiv X x F L z
  have hw := CategoryTheory.congr_fun (stalkTensorIso_naturality_left X x f L) z
  change stalkTensorLinearEquiv X x G L (A.map ((rightTensor X L).map f) z) =
    TensorProduct.map (A.map f).hom LinearMap.id w at hw
  change TensorProduct.rid r (A.obj G) (TensorProduct.congr (LinearEquiv.refl r (A.obj G)) e
    (stalkTensorLinearEquiv X x G L (A.map ((rightTensor X L).map f) z))) =
    (A.map f).hom
      (TensorProduct.rid r (A.obj F) (TensorProduct.congr (LinearEquiv.refl r (A.obj F)) e w))
  rw [hw]
  refine TensorProduct.inductionOn w (fun v b => ?_) (fun v z hv hz => ?_)
  · rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul]
    change TensorProduct.rid r (A.obj G) (((A.map f).hom v) ⊗ₜ[r] e b) =
      (A.map f).hom (TensorProduct.rid r (A.obj F) (v ⊗ₜ[r] e b))
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, map_smul]
  · simp only [map_add, hv, hz]

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "X" n => complexRingedSpace (P n)
local notation "T[" n ", " m "]" => complexProjectiveAnalyticTwistIteration n m

set_option backward.isDefEq.respectTransparency false in
/-- Iterating the trivialization of the degree-one line identifies each twisted stalk functor
with the untwisted stalk functor. -/
def complexProjectiveAnalyticTwistIterationStalkIso (n : ℕ) (x : complexPoints (P n))
    (e : (St[X n, x].obj (complexProjectiveAnalyticTwistLine n 1) : Type)
      ≃ₗ[R[X n, x]] (R[X n, x] : Type)) :
    (m : ℕ) → T[n, m] ⋙ St[X n, x] ≅ St[X n, x]
  | 0 => Functor.leftUnitor _
  | m + 1 =>
    let U := complexProjectiveAnalyticTwist n 1
    Functor.associator U T[n, m] St[X n, x] ≪≫
      Functor.isoWhiskerLeft U (complexProjectiveAnalyticTwistIterationStalkIso n x e m) ≪≫
      sheafRightTensorStalkIso (X n) x e

/-- In the cokernel of an iterated hyperplane transition, every lift of the zero germ is
divisible by the germ of the hyperplane equation in a chosen frame. -/
def ProjectiveHyperplaneAnalyticTransitionStalkStatement : Prop :=
  ∀ (n m : ℕ) (c : Fin (n + 2) → ℂ)
    (F : SheafOfModules (complexHolomorphicRings (P (n + 1)))) (x : complexPoints (P (n + 1)))
    (e : (St[X (n + 1), x].obj (complexProjectiveAnalyticTwistLine (n + 1) 1) : Type)
      ≃ₗ[R[X (n + 1), x]] (R[X (n + 1), x] : Type)),
    let f := T[n + 1, m].map (complexProjectiveHyperplaneMultiplication c F)
    let a := sheafSectionStalkScalar (X (n + 1)) x (complexProjectiveHyperplaneSection c) e
    ∀ v : St[X (n + 1), x].obj (T[n + 1, m + 1].obj F),
      St[X (n + 1), x].map (cokernel.π f) v = 0 →
      ∃ w : St[X (n + 1), x].obj (T[n + 1, m + 1].obj F), a • w = v

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneAnalyticTransitionStalk :
    ProjectiveHyperplaneAnalyticTransitionStalkStatement := by
  intro n m c F x e f a v hv
  let μ := complexProjectiveHyperplaneMultiplication c F
  let π := cokernel.π μ
  let A := St[X (n + 1), x]
  let W := T[n + 1, m]
  let C := PreservesCokernel.iso W μ
  let E := complexProjectiveAnalyticTwistIterationStalkIso (n + 1) x e m
  have hComp : W.map π ≫ C.hom = cokernel.π f := PreservesCokernel.π_iso_hom W μ
  have hZero : (A.map (W.map π ≫ C.hom)) v = 0 := by
    rw [hComp]
    exact hv
  rw [Functor.map_comp] at hZero
  have hZero' : (A.map C.hom).hom ((A.map (W.map π)).hom v) = 0 := hZero
  have hLift : (A.map (W.map π)).hom v = 0 :=
    (ModuleCat.mono_iff_injective (A.map C.hom)).1 inferInstance (by rw [hZero', map_zero])
  have hNaturality := CategoryTheory.congr_fun (E.hom.naturality π) v
  change (E.hom.app (cokernel μ)).hom ((A.map (W.map π)).hom v) =
    (A.map π).hom ((E.hom.app _).hom v) at hNaturality
  have hUntwisted : (A.map π).hom ((E.hom.app _).hom v) = 0 := by
    rw [← hNaturality, hLift, map_zero]
  obtain ⟨w, hw⟩ := exists_smul_of_stalkMap_hyperplaneCokernel_π_eq_zero c F x e _ hUntwisted
  let u := E.app ((complexProjectiveAnalyticTwist (n + 1) 1).obj F)
  change a • w = u.hom.hom v at hw
  refine ⟨u.inv.hom w, ?_⟩
  rw [← u.inv.hom.map_smul, hw]
  exact u.toLinearEquiv.symm_apply_apply v

end Langlands.Cohomology.ArtinComparison
