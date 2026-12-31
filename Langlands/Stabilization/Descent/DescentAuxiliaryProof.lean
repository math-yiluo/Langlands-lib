import Langlands.Stabilization.Descent.DescentAuxiliary
import Langlands.Stabilization.Descent.DescentRowsProof

/-! # Proof of the two character tests at the auxiliary quotient -/

namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v w

namespace DescentAuxiliary

variable {B : Tests.{v,w}} {Y : DescentTerm B} {I : Type u} [Group I] [TopologicalSpace I]
  {ω ωH : I →* ℂˣ} {M V : Subgroup I} {U : Type u} [Group U]
  (L : DescentAuxiliary Y ω ωH M V U)

private theorem kernel_le : L.p.ker ≤ M.comap L.j := by
  rw [L.kernel]
  exact sup_le L.central L.cover

private theorem generates [IsTopologicalGroup I] (h : IsOpen ((M ⊔ V : Subgroup I) : Set I)) :
    M ⊔ V ⊔ Subgroup.closure (Set.range L.rep) = ⊤ := by
  let H := M ⊔ V ⊔ Subgroup.closure (Set.range L.rep)
  have h₁ : M ⊔ V ≤ H := le_sup_left
  have h₂ : L.j.range ≤ H := by
    rintro _ ⟨x, rfl⟩
    have hker : x * (L.s (L.p x))⁻¹ ∈ L.p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, L.section_p (L.p x), mul_inv_cancel]
    have hx : L.j (x * (L.s (L.p x))⁻¹) ∈ M := L.kernel_le hker
    rw [map_mul, map_inv] at hx
    have hs : L.rep (L.p x) ∈ H :=
      (show Subgroup.closure (Set.range L.rep) ≤ H from le_sup_right)
        (Subgroup.subset_closure (Set.mem_range_self _))
    exact (H.mul_mem_cancel_right (H.inv_mem hs)).mp (h₁ ((show M ≤ M ⊔ V from le_sup_left) hx))
  have hd : Dense (H : Set I) := L.dense.mono (show M ⊔ V ⊔ L.j.range ≤ H from sup_le h₁ h₂)
  have hclosed := H.isClosed_of_isOpen (Subgroup.isOpen_mono h₁ h)
  exact SetLike.coe_injective (hclosed.closure_eq.symm.trans hd.closure_eq)

private theorem compare_auxiliary (t : U) :
    L.T t (Y.A.classOf Y.f) = (↑(ωH (L.rep t))⁻¹ : ℂ) • Y.T (Y.A.classOf Y.f) := by
  apply L.determines.eq_of_eval_eq
  intro x
  refine (L.transfer t Y.f ⟨x.val, L.regular t x⟩).trans ?_
  rw [map_smul, Y.matching, Matching.row, Matching.row, L.normalize, map_smul,
    LinearMap.smul_apply]
  rfl

include L in
private theorem compare_at_V (a : V) : (ω a.val : ℂ) • Y.value = (ωH a.val : ℂ) • Y.value := by
  let R : DescentRows Y.M Y.M := ⟨fun x => x.property, fun _ => Equiv.refl _, L.ad a⟩
  -- The orbital law in `DescentRows` evaluates at the inverse permutation
  -- and multiplies by g⁻¹, so take g = ω(a)⁻¹.
  have hl : R.Laws Y.f Y.f 1 (ωH a.val) (ω a.val)⁻¹ := by
    refine ⟨fun _ _ => (one_mul _).symm, L.covariance a, ?_⟩
    intro x t
    have ht := L.isotypic a x ((L.ad a x).symm t)
    rw [Equiv.apply_symm_apply] at ht
    rw [inv_inv]
    exact ht
  have h := (descentRows _ _ _ _ _ R _ _ Y.matching Y.matching L.determines _ _ _ _ _ hl).2.2
  rw [one_mul, inv_inv] at h
  unfold DescentTerm.value
  rw [smul_comm (ω a.val : ℂ), smul_comm (ωH a.val : ℂ)]
  congr 1
  conv =>
    rhs
    rw [h, smul_smul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

end DescentAuxiliary

theorem descentAuxiliary : DescentAuxiliaryStatement.{u,v,w} := by
  intro B Y I _ _ _ ω ωH M V U _ L hM ho
  refine ⟨L.generates ho, fun a ha => L.compare_at_V ⟨a, ha⟩, L.compare_auxiliary, ?_⟩
  let χ := (ω.comp L.j) / (ωH.comp L.j)
  have hk : L.p.ker ≤ χ.ker := by
    intro x hx
    exact div_eq_one.mpr (hM _ (L.kernel_le hx))
  let σ := L.p.liftOfRightInverseAux L.s L.section_p χ hk
  have hs (t : U) : σ t = ω (L.rep t) / ωH (L.rep t) := rfl
  refine ⟨σ, ⟨hs, ?_⟩, fun ψ hψ => MonoidHom.ext fun t => (hψ.1 t).trans (hs t).symm⟩
  intro t
  rw [DescentAuxiliary.summand, L.compare_auxiliary, DescentTerm.value, hs, div_eq_mul_inv,
    smul_smul, smul_smul, Units.val_mul, Units.val_mul]
  congr 1
  ac_rfl

end Langlands.Stabilization.Descent
