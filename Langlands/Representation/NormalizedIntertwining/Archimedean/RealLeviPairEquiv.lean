import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedGrading
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviHermitianPairing
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-! # The binary tensor model for real Levi coefficients -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear LeviTensor
open scoped TensorProduct
open private coordApply_blockDerivative_product from
  Langlands.Representation.NormalizedIntertwining.Archimedean.LeviPairingInvariance
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) {p q : Fin B.length}
  (hpq : p ≠ q) (hc : ∀ j, j = p ∨ j = q)

/-- The compact element in a single block. -/
def realCompactCoordinate (k : leviCompact ℝ B) (j : Fin B.length) :
    Matrix.unitaryGroup (Fin (B.size j)) ℝ :=
  unitaryCompactMatrix ℝ _ ⟨k.val j, mem_unitaryCompact_of_mem_leviCompact k.property j⟩

private theorem pairComplement (hc : ∀ j, j = p ∨ j = q) :
    Subsingleton (↥({q}ᶜ : Set (Fin B.length))) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  exact ((hc x.val).resolve_right x.property).trans ((hc y.val).resolve_right y.property).symm

/-- Split the compact-finite functions on a two-block Levi into an ordinary binary tensor. -/
def realLeviPairEquiv (hpq : p ≠ q) (hc : ∀ j, j = p ∨ j = q) :
    kFiniteLeviProduct π ≃ₗ[ℂ] ↥(π p).KFinite ⊗[ℂ] ↥(π q).KFinite := by
  let _ := pairComplement hc
  let e := PiTensorProduct.subsingletonEquiv (R := ℂ)
    (s := fun j : ({q}ᶜ : Set (Fin B.length)) => (π j.val).KFinite)
    (⟨p,hpq⟩ : ({q}ᶜ : Set (Fin B.length)))
  exact (kFiniteTensorEquiv π).symm.trans
    ((PiTensorProduct.equivPiTensorComplSingletonTensor ℂ (fun j => (π j).KFinite) q).trans
      (e.rTensor _))

local notation "P" => kFiniteTensorEquiv π
local notation "T" => realLeviPairEquiv π hpq hc
local notation "U" => (kFiniteLeviProduct π : Type)
local notation "V" => Block.KFinite (π p)
local notation "W" => Block.KFinite (π q)

theorem realLeviPairEquiv_tprod (v : ∀ j, (π j).KFinite) :
    T (P (PiTensorProduct.tprod ℂ v)) = v p ⊗ₜ[ℂ] v q := by
  simp only [realLeviPairEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, LinearEquiv.rTensor_tmul]
  let _ := pairComplement hc
  exact congrArg (· ⊗ₜ[ℂ] v q) (PiTensorProduct.subsingletonEquiv_apply_tprod (R := ℂ)
    (s := fun j : ({q}ᶜ : Set (Fin B.length)) => (π j.val).KFinite) ⟨p,hpq⟩ (fun j => v j.val))

private theorem levi_ext (f g : U →ₗ[ℂ] V ⊗[ℂ] W)
    (h : ∀ v, f (P (PiTensorProduct.tprod ℂ v)) = g (P (PiTensorProduct.tprod ℂ v)))
    (x : U) : f x = g x := by
  obtain ⟨w,rfl⟩ := (P).surjective x
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c v => rw [map_smul, map_smul, map_smul, h]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]

private theorem levi_compact_tprod (k : leviCompact ℝ B) (v : ∀ j, (π j).KFinite) :
    compactLeviProductRep π k (P (PiTensorProduct.tprod ℂ v)) =
      P (PiTensorProduct.tprod ℂ (fun j => (π j).gkRep (realCompactCoordinate k j) (v j))) := by
  apply Subtype.ext
  funext m
  rw [compactLeviProductRep_apply, kFiniteTensorEquiv_tprod, kFiniteTensorEquiv_tprod]
  have he (j : Fin B.length) : Unitary.toUnits (realCompactCoordinate k j) = k.val j :=
    toUnits_unitaryCompactMatrix ℝ _ ⟨k.val j, mem_unitaryCompact_of_mem_leviCompact k.property j⟩
  apply Finset.prod_congr rfl
  intro j _
  change (v j).val (m j * k.val j) = (v j).val (m j * Unitary.toUnits (realCompactCoordinate k j))
  rw [he]

private theorem levi_factor_tprod (j : Fin B.length)
    (a : Matrix (Fin (B.size j)) (Fin (B.size j)) ℝ) (v : ∀ j, (π j).KFinite) :
    realLeviFactor π j a (P (PiTensorProduct.tprod ℂ v)) =
      P (PiTensorProduct.tprod ℂ (Function.update v j ((π j).gkLie (1 ⊗ₜ[ℝ] a) (v j)))) := by
  apply Subtype.ext
  change coordApply j (blockDerivativeExtension (π j) a) (P (PiTensorProduct.tprod ℂ v)).val = _
  rw [kFiniteTensorEquiv_tprod, kFiniteTensorEquiv_tprod, coordApply_blockDerivative_product]

def RealLeviPairEquivStatement (hpq : p ≠ q) (hc : ∀ j, j = p ∨ j = q) : Prop :=
  let e := realLeviPairEquiv π hpq hc
  (∀ k x, e (compactLeviProductRep π k x) = TensorProduct.map
    ((π p).gkRep (realCompactCoordinate k p)) ((π q).gkRep (realCompactCoordinate k q)) (e x)) ∧
  (∀ a x, e (realLeviFactor π p a x) = LinearMap.rTensor W ((π p).gkLie (1 ⊗ₜ[ℝ] a)) (e x)) ∧
  (∀ a x, e (realLeviFactor π q a x) = LinearMap.lTensor V ((π q).gkLie (1 ⊗ₜ[ℝ] a)) (e x))

theorem realLeviPairEquiv_actions : RealLeviPairEquivStatement π hpq hc := by
  refine ⟨fun k => ?_, fun a => ?_, fun a => ?_⟩
  · apply levi_ext π ((T).toLinearMap.comp (compactLeviProductRep π k))
      ((TensorProduct.map ((π p).gkRep (realCompactCoordinate k p))
         ((π q).gkRep (realCompactCoordinate k q))).comp (T).toLinearMap)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, levi_compact_tprod,
      realLeviPairEquiv_tprod, TensorProduct.map_tmul]
  · apply levi_ext π ((T).toLinearMap.comp (realLeviFactor π p a))
      ((LinearMap.rTensor W ((π p).gkLie (1 ⊗ₜ[ℝ] a))).comp (T).toLinearMap)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, levi_factor_tprod,
      realLeviPairEquiv_tprod, LinearMap.rTensor_tmul, Function.update_self, Function.update_of_ne hpq.symm]
  · apply levi_ext π ((T).toLinearMap.comp (realLeviFactor π q a))
      ((LinearMap.lTensor V ((π q).gkLie (1 ⊗ₜ[ℝ] a))).comp (T).toLinearMap)
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, levi_factor_tprod,
      realLeviPairEquiv_tprod, LinearMap.lTensor_tmul, Function.update_self, Function.update_of_ne hpq]

#check RealLeviPairEquivStatement
end Langlands.NormalizedIntertwining.Archimedean
