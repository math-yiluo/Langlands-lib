import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCrystalProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePull

/-! # Scalar extension of contravariant pullback -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Langlands Langlands.AbelianScheme MulOpposite
open scoped TensorProduct Padic
open Langlands.DieudonneModule

namespace Langlands.Shimura.PEL.KottwitzPointCount
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [CharP k p] [PerfectRing k p] (D : DieudonneRealization p k)
    (A : AbelianScheme (Spec (CommRingCat.of k)))

local notation "G" => A.pDivisibleGroup p
local notation "K" => FractionRing (WittVector p k)
local notation "S" => (D.obj G).RationalSpace
local notation "T" => rationalPDivisibleGroupFunctor (CommRingCat.of k) p
local notation "j" => padicToWittFraction p k
private def localExtend (L : Type) [Field L] [CharZero L] {B V : Type*} [Ring B] [Algebra ℚ B]
    [Ring V] [Algebra L V] (f : B →+* V) : L ⊗[ℚ] B →ₐ[L] V := by
  letI := Algebra.restrictScalars ℚ L V
  letI : IsScalarTower ℚ L V := IsScalarTower.of_algebraMap_eq fun q => rfl
  exact AlgHom.liftEquiv ℚ L B V f.toRatAlgHom

private theorem localExtend_tmul (L : Type) [Field L] [CharZero L] {B V : Type*} [Ring B] [Algebra ℚ B]
    [Ring V] [Algebra L V] (f : B →+* V) (a : L) (b : B) :
    localExtend L f (a ⊗ₜ[ℚ] b) = a • f b := by rfl


private def crystalPull : End0 A →+* (Module.End K S)ᵐᵒᵖ := by
  letI : (T).Additive := by unfold rationalPDivisibleGroupFunctor; infer_instance
  refine {
    toFun := fun f => op (D.rationalMap («G» := G) (H := G) ((T).map f.asHom))
    map_zero' := ?_
    map_add' := ?_
    map_one' := ?_
    map_mul' := ?_ }
  · have h := (T).map_id (Rationalization.of A)
    exact (congrArg (fun z : PDivisibleGroup.RationalHom G G => op (D.rationalMap z)) h).trans
      (congrArg op (D.rationalMap_id G))
  · intro a b
    have h := (T).map_comp b.asHom a.asHom
    exact (congrArg (fun z : PDivisibleGroup.RationalHom G G => op (D.rationalMap z)) h).trans
      (congrArg op (D.rationalMap_comp («G» := G) (H := G) (J := G) ((T).map b.asHom)
        ((T).map a.asHom)))
  · change op (D.rationalMap («G» := G) (H := G) ((T).map
      (0 : Rationalization.of A ⟶ Rationalization.of A))) = 0
    erw [Functor.map_zero, map_zero, MulOpposite.op_zero]
  · intro a b
    change op (D.rationalMap («G» := G) (H := G) ((T).map (a.asHom + b.asHom))) = _
    erw [Functor.map_add, map_add, MulOpposite.op_add]

/-- Pullback, extended to p-adic coefficients, is faithful and commutes
with rational Frobenius on the whole scalar extension. -/
theorem virtualCrystalAction : VirtualCrystalActionStatement p D A := by
  let : Algebra ℚ_[p] K := (j).toAlgebra
  let : CharZero K := Algebra.charZero_of_charZero ℚ_[p] K
  let := Algebra.restrictScalars ℚ_[p] K (Module.End K S)
  let E := localExtend ℚ_[p] (crystalPull p D A)
  let R := AlgHom.opComm E
  have hr (a : ℚ_[p]) (b : End0 A) : R (op (a ⊗ₜ[ℚ] b)) =
      j a • D.rationalMap («G» := G) (H := G) ((T).map b.asHom) := by
    change unop (localExtend ℚ_[p] (crystalPull p D A) (a ⊗ₜ[ℚ] b)) = _
    rw [localExtend_tmul]
    rfl
  refine ⟨R, ?_, fun f => by rw [hr, map_one, one_smul], ?_⟩
  · let e : End0 A ≃ₗ[ℚ] Hom0 A A := CategoryTheory.End.linearEquiv
    let e' := e.baseChange ℚ ℚ_[p] _ _
    let L : ℚ_[p] ⊗[ℚ] Hom0 A A →+ Module.End K S :=
      { toFun := fun x => R (op (e'.symm x))
        map_zero' := by rw [map_zero, MulOpposite.op_zero, map_zero]
        map_add' := fun x y => by rw [map_add, MulOpposite.op_add, map_add] }
    have hl : Function.Injective L := by
      apply virtualCrystalInjection p D A A L
      intro a f
      change R (op (a ⊗ₜ[ℚ] (endToEnd0 A (CategoryTheory.End.of f)))) = _
      rw [hr]
      change j a • D.rationalMap («G» := G) (H := G) ((T).map (homToHom0 f :
        Rationalization.of A ⟶ Rationalization.of A)) = _
      erw [rationalPDivisibleGroupFunctor_map_homToHom0, D.rationalMap_ofHom]
      rfl
    intro a b h
    apply unop_injective
    apply e'.injective
    apply hl
    change R (op (e'.symm (e' a.unop))) = R (op (e'.symm (e' b.unop)))
    rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, op_unop, op_unop]
  · intro c x
    obtain ⟨z, rfl⟩ := op_surjective c
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [MulOpposite.op_add, map_add, LinearMap.add_apply, hz, hw]
    | tmul a f =>
      rw [hr, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
      change WittVector.FractionRing.frobenius p k (j a) • _ = _
      rw [frobenius_padicToWittFraction, D.rationalMap_intertwines]

end Langlands.Shimura.PEL.KottwitzPointCount
