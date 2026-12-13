import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

/-! # Local commutant action on a rational Dieudonné module -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct
namespace VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (Δ : VirtualDieudonne p k)
    {F : Type} [CommRing F] [Algebra ℚ F] (ρ : F →+* End0 B)

local notation "G" => B.pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "j" => DieudonneModule.padicToWittFraction p k

/-- The pull of a commutative endomorphism algebra is multiplicative. -/
def pullAction :
    letI := Δ.charP
    letI := Δ.perfect
    F →+* Module.End QW S := by
  letI := Δ.charP
  letI := Δ.perfect
  refine {
    toFun := fun b => Δ.pull p k B B (ρ b).asHom
    map_add' := fun a b => by rw [map_add]; exact Δ.pull_add _ _
    map_zero' := ?_
    map_one' := ?_
    map_mul' := ?_ }
  · rw [map_one]
    change Δ.pull p k B B (homToHom0 (𝟙 B)) = _
    rw [Δ.pull_ofHom, CategoryTheory.Functor.map_id, Δ.realization.map_id, LinearMap.baseChange_id]
    rfl
  · intro a b
    rw [mul_comm, map_mul, end0_mul]
    exact Δ.pull_comp (ρ a).asHom (ρ b).asHom
  · rw [map_zero]
    change Δ.pull p k B B (0 : Hom0 B B) = 0
    simpa only [zero_smul, Rat.cast_zero] using Δ.pull_smul 0 (0 : Hom0 B B)

/-- Extend the commuting action to the local tensor algebra at `p`. -/
def localPullAction :
    letI := Δ.charP
    letI := Δ.perfect
    ℚ_[p] ⊗[ℚ] F →+* Module.End QW S := by
  letI := Δ.charP
  letI := Δ.perfect
  letI : Algebra ℚ_[p] QW := (j).toAlgebra
  letI : CharZero QW := Algebra.charZero_of_charZero ℚ_[p] QW
  letI := Algebra.restrictScalars ℚ QW (Module.End QW S)
  exact (Algebra.TensorProduct.lift
    ((algebraMap QW (Module.End QW S)).comp j).toRatAlgHom (pullAction Δ ρ).toRatAlgHom
    (fun a b => Algebra.commutes (j a) (pullAction Δ ρ b))).toRingHom

theorem localPullAction_tmul (a : ℚ_[p]) (b : F) :
    letI := Δ.charP
    letI := Δ.perfect
    localPullAction Δ ρ (a ⊗ₜ[ℚ] b) = j a • Δ.pull p k B B (ρ b).asHom := by
  let := Δ.charP
  let := Δ.perfect
  rfl

theorem localPullAction_smul (a : ℚ_[p]) (z : ℚ_[p] ⊗[ℚ] F) :
    letI := Δ.charP
    letI := Δ.perfect
    localPullAction Δ ρ (a • z) = j a • localPullAction Δ ρ z := by
  let := Δ.charP
  let := Δ.perfect
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | tmul t b => rw [TensorProduct.smul_tmul', smul_eq_mul, localPullAction_tmul,
      localPullAction_tmul, map_mul, mul_smul]

theorem localPullAction_commute (z : ℚ_[p] ⊗[ℚ] F) (f : Hom0 B B)
    (hf : ∀ b, comp0 B B B f (ρ b).asHom = comp0 B B B (ρ b).asHom f) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ x, Δ.pull p k B B f (localPullAction Δ ρ z x) = localPullAction Δ ρ z (Δ.pull p k B B f x) := by
  let := Δ.charP
  let := Δ.perfect
  intro x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    have h := congrArg (Δ.pull p k B B) (hf b)
    rw [Δ.pull_comp, Δ.pull_comp] at h
    rw [localPullAction_tmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    exact congrArg (fun y => j a • y) (DFunLike.congr_fun h x)

theorem localPullAction_frobenius (z : ℚ_[p] ⊗[ℚ] F) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ x, localPullAction Δ ρ z ((M).rationalFrobenius x) =
      (M).rationalFrobenius (localPullAction Δ ρ z x) := by
  let := Δ.charP
  let := Δ.perfect
  intro x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [localPullAction_tmul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
    change _ = WittVector.FractionRing.frobenius p k (j a) • _
    rw [DieudonneModule.frobenius_padicToWittFraction]
    exact congrArg (fun y : S => j a • y) (Δ.realization.rationalMap_intertwines
      (virtualTowerMap p k (X := B) (Y := B) (ρ b).asHom) x).symm

variable {P : Prerequisites.{0}} {Y : DualWitness B}
    (i : (Y.dual P).pDivisibleGroup p ≅ (B.pDivisibleGroup p).dual Δ.exactness)
    (lam : Hom0 B (Y.dual P)) (σ : F →ₐ[ℚ] F)

/-- The rational adjoint relation implies its local analogue on dual functionals. -/
theorem localPullAction_adjoint (hi : IsWeilDual B Y Δ i)
    (h : ∀ b, comp0 _ _ _ (ρ (σ b)).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (ρ b).asHom)) (z : ℚ_[p] ⊗[ℚ] F) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW S, frameOperator i lam (φ.comp (localPullAction Δ ρ z)) =
      localPullAction Δ ρ (Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) σ z)
        (frameOperator i lam φ) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, LinearMap.comp_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, localPullAction_tmul,
      localPullAction_tmul, LinearMap.comp_smul, map_smul, LinearMap.smul_apply]
    apply congrArg (fun y : S => j a • y)
    have he := congrArg (Δ.pull p k B (Y.dual P)) (h b)
    rw [Δ.pull_comp, Δ.pull_comp] at he
    change Δ.pull p k B (Y.dual P) lam
      (extendDualLift QW (weilDualLift i) (φ.comp (Δ.pull p k B B (ρ b).asHom))) = _
    rw [weilDualLift_rational i hi]
    exact DFunLike.congr_fun he.symm (extendDualLift QW (weilDualLift i) φ)

/-- A scalar and a local norm give the exact change of the frame operator. -/
theorem localPullAction_norm (hi : IsWeilDual B Y Δ i)
    (h : ∀ b, comp0 _ _ _ (ρ (σ b)).asHom lam =
      comp0 _ _ _ lam (Y.rationalMap P Y (ρ b).asHom))
    (b b' : F) (a : ℚ_[p]) (z : ℚ_[p] ⊗[ℚ] F)
    (hz : 1 ⊗ₜ[ℚ] b' = a • ((1 ⊗ₜ[ℚ] b) *
      Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) σ z * z)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ φ : Module.Dual QW S, frameOperator i (comp0 _ _ _ (ρ b').asHom lam) φ =
      j a • localPullAction Δ ρ z
        (frameOperator i (comp0 _ _ _ (ρ b).asHom lam) (φ.comp (localPullAction Δ ρ z))) := by
  let := Δ.charP
  let := Δ.perfect
  intro φ
  have ht (x : F) (ψ : Module.Dual QW S) :
      frameOperator i (comp0 _ _ _ (ρ x).asHom lam) ψ =
        localPullAction Δ ρ (1 ⊗ₜ[ℚ] x) (frameOperator i lam ψ) := by
    rw [localPullAction_tmul, map_one, one_smul]
    unfold frameOperator
    rw [Δ.pull_comp]
    rfl
  rw [ht, ht, localPullAction_adjoint Δ ρ i lam σ hi h, hz, localPullAction_smul,
    mul_comm _ z, map_mul, map_mul, LinearMap.smul_apply, Module.End.mul_apply,
    Module.End.mul_apply]
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
