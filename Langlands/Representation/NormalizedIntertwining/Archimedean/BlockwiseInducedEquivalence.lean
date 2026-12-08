import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Induction of blockwise equivalences

A family of equivalences of the inducing K-finite block spaces gives an equivalence of the
induced K-finite modules. The tensor transfer in each direction preserves the induced
spaces and the two transfers are inverse.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π δ : Blocks F B}

private def inducedTransferData_of_blockwiseEquiv (s : Fin B.length → ℂ)
    (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite)
    (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (δ i).gkRep (δ i).gkLie) :
    TransferData F B s (fun i => (δ i).KFinite) := by
  refine inducedTransferData s π (fun i v hv => (δ i).smooth v hv.1) (blockForward δ E)
    (fun i v hv => by rw [blockForward_apply (E := E) hv]; exact (E i ⟨v, hv⟩).2) ?_ ?_
  · intro i v hv k hk
    let K : unitaryCompact F (B.size i) := ⟨k, hk⟩
    let q := compactToUnitary K
    have hq : Unitary.toUnits q = k := toUnits_compactToUnitary K
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).1 q ⟨v, hv⟩
    have hm : (fun t => v (t * k)) ∈ (π i).KFinite := by
      have h := ((π i).gkRep q ⟨v, hv⟩).2
      change (fun t => v (t * Unitary.toUnits q)) ∈ (π i).KFinite at h
      rwa [hq] at h
    rw [blockForward_apply hm, blockForward_apply hv]
    have heq : (((π i).gkRep q ⟨v, hv⟩).val) = fun t => v (t * k) := by
      change (fun t => v (t * Unitary.toUnits q)) = _
      rw [hq]
    have h := congrArg Subtype.val he
    change (E i ((π i).gkRep q ⟨v, hv⟩)).val =
      fun t => (E i ⟨v, hv⟩).val (t * Unitary.toUnits q) at h
    rw [hq] at h
    have hsub : (⟨_, hm⟩ : (π i).KFinite) = (π i).gkRep q ⟨v, hv⟩ := Subtype.ext heq.symm
    rwa [hsub]
  · intro i v hv X
    have he := (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).2 (1 ⊗ₜ X) ⟨v, hv⟩
    have hder (b : Block F (B.size i)) (w : b.KFinite) :
        (b.gkLie (1 ⊗ₜ X) w).val = rightDerivative (matrixModel F (B.size i)) X w.val := by
      rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe]
    have hπ := hder (π i) ⟨v, hv⟩
    have hδ := hder (δ i) (E i ⟨v, hv⟩)
    have hm : rightDerivative (matrixModel F (B.size i)) X v ∈ (π i).KFinite :=
      hπ ▸ ((π i).gkLie (1 ⊗ₜ X) ⟨v, hv⟩).2
    rw [blockForward_apply hm, blockForward_apply hv]
    have hsub : (⟨_, hm⟩ : (π i).KFinite) = (π i).gkLie (1 ⊗ₜ X) ⟨v, hv⟩ :=
      Subtype.ext hπ.symm
    rw [hsub]
    exact (congrArg Subtype.val he).trans hδ

/-- Induce an equivalence of the block Harish-Chandra modules to an equivalence on the
ambient K-finite function realizations. -/
def inducedEquiv_of_blockwiseEquiv (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite)
    (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (δ i).gkRep (δ i).gkLie) :
    inducedKFinite π s ≃ₗ[ℂ] inducedKFinite δ s := by
  let D := inducedTransferData_of_blockwiseEquiv s E hE
  let D' := inducedTransferData_of_blockwiseEquiv s (fun i => (E i).symm)
    (fun i => symm_mem_coefficientIntertwiners (E i) (hE i))
  refine restrictEquiv (D.transfer κ) (D'.transfer κ)
    (fun f hf => D.transfer_mem_inducedKFinite κ hf) (fun f hf => D'.transfer_mem_inducedKFinite κ hf)
    (fun f hf => D.transfer_transfer κ D' ?_ hf) (fun f hf => D'.transfer_transfer κ D ?_ hf)
  · intro i v hv
    change blockForward π (fun i => (E i).symm) i (blockForward δ E i v) = v
    rw [blockForward_apply hv, blockForward_apply (E i ⟨v, hv⟩).2]
    exact congrArg Subtype.val ((E i).symm_apply_apply ⟨v, hv⟩)
  · intro i v hv
    change blockForward δ E i (blockForward π (fun i => (E i).symm) i v) = v
    rw [blockForward_apply hv, blockForward_apply ((E i).symm ⟨v, hv⟩).2]
    exact congrArg Subtype.val ((E i).apply_symm_apply ⟨v, hv⟩)

/-- The induced equivalence commutes with the compact group and Lie algebra actions. -/
theorem inducedEquiv_of_blockwiseEquiv_mem_intertwiners (κ : CompactFactor F N) (s : Fin B.length → ℂ)
    (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite)
    (hE : ∀ i, (E i).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (π i).gkRep (π i).gkLie (δ i).gkRep (δ i).gkLie) :
    (inducedEquiv_of_blockwiseEquiv κ s E hE).toLinearMap ∈
      HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
        (inducedRep δ s) (inducedLie δ s) := by
  let D := inducedTransferData_of_blockwiseEquiv s E hE
  rw [inducedEquiv_of_blockwiseEquiv, restrictEquiv_toLinearMap]
  exact restrict_mem_coefficientIntertwiners
    (fun f (hf : f ∈ inducedSpace π s) => hf.1)
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X)
    (fun f (hf : f ∈ inducedSpace δ s) => hf.1)
    (fun k _ _ hf => rightTranslation_mem_inducedSpace hf k)
    (fun X _ hf => rightDerivative_mem_inducedSpace hf X) (D.transfer κ)
    (fun f hf => D.transfer_mem_inducedKFinite κ hf)
    (fun f hf k hk => D.transfer_rightTranslation κ hf hk)
    (fun f hf X => (D.transfer_rightDerivative κ hf X).symm)

end LeviTensor
end Langlands.NormalizedIntertwining.Archimedean
