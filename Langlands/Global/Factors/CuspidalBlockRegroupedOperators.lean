import Langlands.Global.Factors.CuspidalBlockPlaceCoefficients
import Langlands.Global.Factors.GroupedTensorOperatorRegrouping

/-! # One-place Lie operators on regrouped cuspidal block tensors -/

noncomputable section

open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

universe u uQ

namespace Langlands.Global.CuspidalBlockInduction

open Automorphic FiniteAdelicGL AdelicBlockParabolic InfinitePlaceFamily
open AdelicBlockScalarSections
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

private theorem groupedPlaceOperator_intertwines_tmul
    {I J : Type*} {A : I → Type*} {C : J → I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    [∀ p i, AddCommGroup (C p i)] [∀ p i, Module ℂ (C p i)]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [DecidableEq I] [DecidableEq J] [Fintype I] [Finite J]
    (L : (⨂[ℂ] i, A i) ⊗[ℂ] (⨂[ℂ] p, (⨂[ℂ] i, C p i)) →ₗ[ℂ] (⨂[ℂ] i, W i))
    (e : ∀ i, A i ⊗[ℂ] (⨂[ℂ] p, C p i) →ₗ[ℂ] W i)
    (hL : ∀ (a : ∀ i, A i) (c : ∀ p i, C p i), L (groupedPure a c) =
      PiTensorProduct.tprod ℂ (fun i => e i (a i ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun p => c p i))))
    (p : J) (X : ∀ i, Module.End ℂ (C p i)) (Z : ∀ i, Module.End ℂ (W i))
    (h : ∀ i a c, e i (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (Function.update c p (X i (c p)))) =
      Z i (e i (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ c)))
    (a : ⨂[ℂ] i, A i) (b : ⨂[ℂ] p, (⨂[ℂ] i, C p i)) :
    L (a ⊗ₜ[ℂ] groupedPlaceOperator p X b) =
      (∑ i, FiniteTensor.slotAlgebraHom i (Z i)) (L (a ⊗ₜ[ℂ] b)) :=
  LinearMap.congr_fun (groupedPlaceOperator_intertwines L e hL p X Z h) (a ⊗ₜ[ℂ] b)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
variable {r k : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = r + 1)
variable {T : ∀ i, CuspidalOperatorRealization F (m i)}
variable (P : ∀ i, CuspidalSpectralPresentation.{u, uQ} (T i))
variable (h : ∀ i, HasIrreducibleAdmissibleComponents (P i))

local notation "B" => blockShape hm
local notation "D" => finiteReferences hm P
local notation "S" => (fun i : Fin k => CuspidalOperatorRealization.realization (T i))
local notation "CF" => (fun i : Fin k => BlockInducedReferences.BlockCoefficients D i)
local notation "CI" => (fun (p : Index F) (i : Fin k) => InfiniteBlockCoefficient T i p)

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance {n : ℕ} (R : OperatorRealization F n) : AddCommGroup R.Space := Submodule.addCommGroup _
private local instance {n : ℕ} {v : FinitePlace F} (R : LocalRealization F n v) : AddCommGroup R.Space :=
  Submodule.addCommGroup _
private local instance (p : Index F) (i : Fin k) : AddCommGroup (CI p i) := Submodule.addCommGroup _
private abbrev finiteBlockSystem (i : Fin k) :=
  RestrictedTensor.systemMap ℂ (fun v => ((P i).localComponent v).Space)
    (D).exceptional (fun v => (D).blockReference v i)

private local instance finiteBlockGroup (i : Fin k) : AddCommGroup (CF i) :=
  DirectLimit.instAddCommGroupOfAddMonoidHomClass (f := finiteBlockSystem hm P i)

local notation "FinCoeff" => (⨂[ℂ] i, CF i)
local notation "InfCoeff" => (⨂[ℂ] p, InfinitePlaceCoefficients T p)
local notation "V" => (fun i : Fin k => OperatorRealization.Space (S i))
local notation "U" => (⨂[ℂ] i, V i)

/-- The actual place coefficient tensor with the factors regrouped by cuspidal block. -/
def groupedBlockTensorEquiv : FinCoeff ⊗[ℂ] InfCoeff ≃ₗ[ℂ] U :=
  (groupedCoefficientEquiv hm P h).trans (coefficientEquiv F B S).symm

local notation "L" => groupedBlockTensorEquiv hm P h

set_option linter.unusedSectionVars false in
theorem coefficientEquiv_groupedBlockTensorEquiv (x : FinCoeff ⊗[ℂ] InfCoeff) :
    coefficientEquiv F B S (L x) = groupedCoefficientEquiv hm P h x :=
  (coefficientEquiv F B S).apply_symm_apply (groupedCoefficientEquiv hm P h x)

set_option linter.unusedSectionVars false in
theorem groupedBlockTensorEquiv_pure (a : ∀ i, CF i) (c : ∀ p i, CI p i) :
    L (groupedPure a c) = PiTensorProduct.tprod ℂ (fun i => blockVectorEquiv hm P h i
      (a i ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun p => c p i))) :=
  let v := fun i => blockVectorEquiv hm P h i
    (a i ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun p => c p i)
  let hv := fun z : FullLevi F B =>
    (groupedCoefficientEquiv_tprod hm P h a c z).trans (coefficientEquiv_tprod_apply F B S v z).symm
  (LinearEquiv.symm_apply_eq (coefficientEquiv F B S)).mpr (Subtype.ext (funext hv))

set_option linter.unusedSectionVars false in
private theorem blockVectorEquiv_placeLie_update (i : Fin k) (p : Index F)
    (Y : Lie (m i + 1) p) (a : CF i) (c : ∀ q, CI q i) :
    blockVectorEquiv hm P h i (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ
      (Function.update c p ((T i).placeDensityModels.sourceLie p Y (c p)))) =
      (S i).placeLieFamily p Y (blockVectorEquiv hm P h i (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ c)) := by
  let d := Function.update c p ((T i).placeDensityModels.sourceLie p Y (c p))
  let e := (blockTensorPresentationEquiv hm P i).toLinearEquiv
  let Q := (P i).allPlaceTensorEquiv (h i)
  have he (b : ⨂[ℂ] q, CI q i) : blockVectorEquiv hm P h i (a ⊗ₜ[ℂ] b) = Q (e a ⊗ₜ[ℂ] b) :=
    congrArg Q (TensorProduct.congr_tmul e (LinearEquiv.refl ℂ _) a b)
  have hlocal : d p = (T i).placeDensityModels.sourceLie p Y (c p) := Function.update_self ..
  have hother (q : Index F) (hq : q ≠ p) : d q = c q := Function.update_of_ne hq ..
  exact (he _).trans (((P i).allPlaceTensorEquiv_lie (h i) p Y (e a) c d hother hlocal).trans
    (congrArg ((S i).placeLieFamily p Y) (he _).symm))

set_option linter.unusedSectionVars false in
/-- The actual one-place Lie sum retains the block operators under regrouping. -/
theorem groupedBlockTensorEquiv_placeLie (p : Index F) (Y : ∀ i, Lie (m i + 1) p)
    (a : FinCoeff) (b : InfCoeff) :
    L (a ⊗ₜ[ℂ] groupedPlaceOperator p (fun i => (T i).placeDensityModels.sourceLie p (Y i)) b) =
      (∑ i, FiniteTensor.slotAlgebraHom i ((S i).placeLieFamily p (Y i))) (L (a ⊗ₜ[ℂ] b)) :=
  let e := fun i : Fin k => (blockVectorEquiv hm P h i).toLinearMap
  let X := fun i : Fin k => (T i).placeDensityModels.sourceLie p (Y i)
  let Z := fun i : Fin k => (S i).placeLieFamily p (Y i)
  @groupedPlaceOperator_intertwines_tmul (Fin k) (Index F) CF (fun p i => ↥(CI p i))
    (finiteBlockGroup hm P) (fun i => DirectLimit.instModule (f := finiteBlockSystem hm P i))
    (fun p i => Submodule.addCommGroup (CI p i)) (fun p i => Submodule.module (CI p i))
    V (fun i => Submodule.addCommGroup (S i).Space) (fun i => Submodule.module (S i).Space)
    inferInstance inferInstance (Fin.fintype k) inferInstance (L).toLinearMap e
    (groupedBlockTensorEquiv_pure hm P h) p X Z
    (fun i => blockVectorEquiv_placeLie_update hm P h i p (Y i)) a b

end Langlands.Global.CuspidalBlockInduction
