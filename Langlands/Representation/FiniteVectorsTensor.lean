import Langlands.Representation.FiniteVectors
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-! # Finite vectors with a trivial tensor factor -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.FiniteVectors

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (M : Type*) [AddCommGroup M] [Module k M]

local notation "F" => (subrepresentation ρ).toSubmodule
local notation "τ" => ρ.tprod (1 : Representation k G M)
local notation "Ft" => (subrepresentation τ).toSubmodule

private def tensorTrivialMap : F ⊗[k] M →ₗ[k] Ft :=
  ((F).subtype.rTensor M).codRestrict Ft fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul f m =>
      let T : ρ.IntertwiningMap τ :=
        { toLinearMap := (TensorProduct.mk k V M).flip m
          isIntertwining' := fun g => by
            ext v
            simp [Representation.tprod_apply, TensorProduct.map_tmul] }
      exact (show IsFiniteVector ρ f.val from f.2).map T
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      exact (Ft).add_mem h₁ h₂

set_option maxHeartbeats 600000 in
/-- Tensoring by a vector space with trivial group action commutes with
taking the subrepresentation of finite vectors. -/
def tensorTrivialEquiv :
    ((representation ρ).tprod (1 : Representation k G M)).Equiv (representation τ) := by
  let T := tensorTrivialMap ρ M
  have hinj : Function.Injective T := by
    intro x y h
    apply Module.Flat.rTensor_preserves_injective_linearMap (F).subtype (Submodule.subtype_injective F)
    exact congrArg (fun z : Ft => (z : V ⊗[k] M)) h
  have hsurj : Function.Surjective T := by
    classical
    rintro ⟨z, hz⟩
    let b := Module.Free.chooseBasis k M
    let e := TensorProduct.equivFinsuppOfBasisRight (M := V) b
    let coord (i : Module.Free.ChooseBasisIndex k M) : (τ).IntertwiningMap ρ :=
      { toLinearMap := (Finsupp.lapply i).comp e.toLinearMap
        isIntertwining' := fun g => by
          ext v m
          simp [e, Representation.tprod_apply, TensorProduct.map_tmul] }
    have hmem (i) : e z i ∈ F := (show IsFiniteVector τ z from hz).map (coord i)
    refine ⟨∑ i ∈ (e z).support, (⟨e z i, hmem i⟩ : F) ⊗ₜ b i, ?_⟩
    apply Subtype.ext
    change (F).subtype.rTensor M (∑ i ∈ (e z).support, (⟨e z i, hmem i⟩ : F) ⊗ₜ b i) = z
    simp only [map_sum, LinearMap.rTensor_tmul, Submodule.coe_subtype]
    rw [← show e.symm (e z) = ∑ i ∈ (e z).support, e z i ⊗ₜ b i from
      TensorProduct.equivFinsuppOfBasisRight_symm_apply b (e z), e.symm_apply_apply]
  refine Representation.Equiv.mk (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩) ?_
  intro g
  ext v m
  change (F).subtype.rTensor M (((representation ρ).tprod (1 : Representation k G M)) g
    (v ⊗ₜ m)) = τ g ((F).subtype.rTensor M (v ⊗ₜ m))
  simp [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
  rfl

@[simp]
theorem tensorTrivialEquiv_coe (z : F ⊗[k] M) :
    (tensorTrivialEquiv ρ M z : V ⊗[k] M) = (F).subtype.rTensor M z :=
  rfl

end Langlands.FiniteVectors
