import Langlands.Stabilization.Spectral.CentralTransfer
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Descent of the central character and covariance of the transferred form -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Spectral

universe u v w t

/-- Translation of a matching row supplies the inverse factor character. -/
theorem CentralRow.translate {A B : Tests.{u,v}} {m : Matching A B}
    {L : Module.End ℂ A.Q} {R : Module.End ℂ B.Q} {a : ℂˣ} (C : CentralRow m L R a)
    (hd : m.Determines) {T : A.Q →ₗ[ℂ] B.Q} (hT : m.IsTransfer T) (x : A.Q) :
    T (L x) = (a : ℂ)⁻¹ • R (T x) := by
  apply hd.eq_of_eval_eq
  intro k
  obtain ⟨j, rfl⟩ := C.shift.surjective k
  rw [hT.eval_apply, C.shifted_row, map_smul, C.aux_eval, hT.eval_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [C.factor j i hi, C.ambient_eval j i hi, LinearMap.smul_apply, smul_eq_mul, mul_assoc]

section Center

variable {Z₁ Z Z' : Type w} [Group Z₁] [Group Z] [Group Z']
  {p : Z₁ →* Z'} {r : Z →* Z'}

/-- Every ambient central point is the second coordinate of a central pair. -/
private theorem lift_pair (hp : Function.Surjective p) (z : Z) :
    ∃ t : centralPairs p r, t.val.2 = z := by
  obtain ⟨y, hy⟩ := hp (r z)
  exact ⟨⟨(y,z), hy⟩, rfl⟩

/-- The ratio character on the fiber product descends to the ambient center. -/
theorem centralPair_character (hp : Function.Surjective p) (lam : centralPairs p r →* ℂˣ)
    (χ : Z₁ →* ℂˣ) (hc : ∀ z : centralPairs p r, z.val.2 = 1 → χ z.val.1 = lam z) :
    ∃! μ : Z →* ℂˣ, ∀ z : centralPairs p r, μ z.val.2 = (lam z)⁻¹ * χ z.val.1 := by
  let s : centralPairs p r →* Z := (MonoidHom.snd Z₁ Z).comp (centralPairs p r).subtype
  let b : centralPairs p r →* Z₁ := (MonoidHom.fst Z₁ Z).comp (centralPairs p r).subtype
  let d : centralPairs p r →* ℂˣ := lam⁻¹ * χ.comp b
  have hs : Function.Surjective s := lift_pair hp
  have hk : s.ker ≤ d.ker := by
    intro z hz
    change (lam z)⁻¹ * χ z.val.1 = 1
    rw [hc z hz, inv_mul_cancel]
  let e := QuotientGroup.quotientKerEquivOfSurjective s hs
  let μ := (QuotientGroup.lift s.ker d hk).comp e.symm.toMonoidHom
  have hμ (z : centralPairs p r) : μ z.val.2 = (lam z)⁻¹ * χ z.val.1 := by
    change QuotientGroup.lift s.ker d hk (e.symm (e (QuotientGroup.mk z))) = d z
    rw [e.symm_apply_apply]
    rfl
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  apply MonoidHom.ext
  intro z
  obtain ⟨y, rfl⟩ := lift_pair (r := r) hp z
  exact (hν y).trans (hμ y).symm

end Center

/-- Dedekind independence splits a stable sum according to its central characters. -/
theorem stable_sum_iff {Z₁ : Type w} [Group Z₁] {ι : Type t} [Fintype ι]
    (B : Tests.{u,v}) (R : Z₁ → Module.End ℂ B.Test)
    (hR : ∀ z, Set.MapsTo (R z) B.kernel B.kernel)
    (χ : ι → Z₁ →* ℂˣ) (hi : Function.Injective χ)
    (π : ι → B.Test →ₗ[ℂ] ℂ) (hπ : ∀ i z f, π i (R z f) = (χ i z : ℂ) * π i f) :
    B.kernel ≤ LinearMap.ker (∑ i, π i) ↔ ∀ i, B.kernel ≤ LinearMap.ker (π i) := by
  constructor
  · intro hs i f hf
    let c : ι → Z₁ →* ℂ := fun j => (Units.coeHom ℂ).comp (χ j)
    have hci : Function.Injective c := by
      intro j k he
      apply hi
      exact MonoidHom.ext fun z => Units.ext (DFunLike.congr_fun he z)
    have hlin := (linearIndependent_monoidHom Z₁ ℂ).comp c hci
    apply Fintype.linearIndependent_iff.mp hlin (fun j => π j f) _ i
    funext z
    have h : (∑ j, π j) (R z f) = 0 := hs (hR z hf)
    rw [LinearMap.sum_apply] at h
    rw [Finset.sum_apply, Pi.zero_apply, ← h]
    apply Finset.sum_congr rfl
    intro j _
    change π j f * (χ j z : ℂ) = π j (R z f)
    rw [hπ, mul_comm]
  · intro hs f hf
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => hs i hf

/-- Central character compatibility of transfer and the splitting of stable
central sums. -/
theorem centralTransfer : CentralTransferStatement.{u,v,w,t} := by
  refine ⟨?_, stable_sum_iff⟩
  intro Z₁ Z Z' _ _ _ p r hp lam χ hc
  obtain ⟨μ, hμ, huniq⟩ := centralPair_character hp lam χ hc
  refine ⟨μ, ⟨hμ, ?_⟩, fun ν hν => huniq ν hν.1⟩
  intro A B m hd T hT L R C π hπ z x
  obtain ⟨y, rfl⟩ := lift_pair (r := r) hp z
  rw [(C y).translate hd hT, map_smul, smul_eq_mul, hπ, hμ, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_assoc]

end Langlands.Stabilization.Spectral
