import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittFaithful
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Faithful actions on the dual rational Dieudonné module -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
open AbelianScheme DieudonneModule

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (Δ : VirtualDieudonne p k) (B : AbelianScheme (Spec (CommRingCat.of k)))
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (B.pDivisibleGroup p)
local notation "S" => (M).RationalSpace
local notation "j" => padicToWittFraction p k
local notation "Y" => Module.Dual L S
variable {C : Type} [Ring C] [Algebra ℚ C] (ρ : C →ₐ[ℚ] End0 B)

/-- Dualizing the contravariant realization gives a left action. -/
def dualRepresentation :
    letI := Δ.charP
    letI := Δ.perfect
    C →+* Module.End L Y := by
  letI := Δ.charP
  letI := Δ.perfect
  refine {
    toFun := fun a => (Δ.pull p k B B (ρ a).asHom).dualMap
    map_zero' := ?_
    map_one' := ?_
    map_add' := ?_
    map_mul' := ?_ }
  · rw [map_one]
    change (Δ.pull p k B B (homToHom0 (𝟙 B))).dualMap = _
    rw [Δ.pull_ofHom, CategoryTheory.Functor.map_id, Δ.realization.map_id, LinearMap.baseChange_id]
    rfl
  · intro a b
    rw [map_mul, end0_mul]
    change (Δ.pull p k B B (comp0 B B B (ρ b).asHom (ρ a).asHom)).dualMap = _
    rw [Δ.pull_comp]
    rfl
  · rw [map_zero]
    change (Δ.pull p k B B (0 : Hom0 B B)).dualMap = _
    have he := Δ.pull_smul 0 (0 : Hom0 B B)
    rw [zero_smul, Rat.cast_zero, zero_smul] at he
    rw [he]
    ext; simp
  · intro a b
    rw [map_add]
    change (Δ.pull p k B B ((ρ a).asHom + (ρ b).asHom)).dualMap = _
    rw [Δ.pull_add]
    ext; simp

private def extendAction {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]
    (f : C →+* Module.End E V) : E ⊗[ℚ] C →ₐ[E] Module.End E V := by
  letI := Algebra.restrictScalars ℚ E (Module.End E V)
  exact AlgHom.liftEquiv ℚ E _ _ f.toRatAlgHom

/-- Extend an action on the abelian scheme to an action on the dual
isocrystal with coefficients in the full Witt fraction field. -/
def dualAction :
    letI := Δ.charP
    letI := Δ.perfect
    letI : CharZero L := charZero_of_injective_ringHom (j).injective
    L ⊗[ℚ] C →ₐ[L] Module.End L Y := by
  letI := Δ.charP
  letI := Δ.perfect
  letI : CharZero L := charZero_of_injective_ringHom (j).injective
  exact extendAction (E := L) (V := Y) (dualRepresentation Δ B ρ)

theorem dualAction_tmul :
    letI := Δ.charP
    letI := Δ.perfect
    letI : CharZero L := charZero_of_injective_ringHom (j).injective
    ∀ (a : L) (b : C) (φ : Y) (x : S), dualAction Δ B ρ (a ⊗ₜ[ℚ] b) φ x =
      a * φ (Δ.pull p k B B (ρ b).asHom x) := fun _ _ _ _ => rfl

theorem dualAction_injective (hρ : Function.Injective ρ) :
    letI := Δ.charP
    letI := Δ.perfect
    letI : CharZero L := charZero_of_injective_ringHom (j).injective
    Function.Injective (dualAction Δ B ρ) := by
  let := Δ.charP
  let := Δ.perfect
  let : CharZero L := charZero_of_injective_ringHom (j).injective
  let u : C →ₗ[ℚ] Hom0 B B := (AddMonoidHom.mk' (fun c => (ρ c).asHom)
    (fun c d => by rw [map_add]; rfl)).toRatLinearMap
  have hu : Function.Injective u := fun _ _ h => hρ (End.ext h)
  let T := (pullLinear Δ B).liftBaseChange L
  have he (z : L ⊗[ℚ] C) (φ : Y) (x : S) :
      dualAction Δ B ρ z φ x = φ (T (u.baseChange L z) x) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
    | tmul a b =>
      rw [dualAction_tmul, LinearMap.baseChange_tmul]
      change _ = φ (((pullLinear Δ B).liftBaseChange L (a ⊗ₜ[ℚ] u b)) x)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, map_smul]
      rfl
  intro x y h
  apply Module.Flat.lTensor_preserves_injective_linearMap («M» := L) u hu
  apply pullLinear_injective Δ B
  apply LinearMap.ext
  intro z
  apply Module.eval_apply_injective L
  apply LinearMap.ext
  intro φ
  exact (he x φ z).symm.trans ((congrArg (fun t : Module.End L Y => t φ z) h).trans (he y φ z))

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualWitt
