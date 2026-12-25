import Langlands.Stabilization.Descent.SplittingExtension

/-! # Propagation of comparison and stability along a splitting formula -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.SimultaneousTransfer
open scoped TensorProduct Classical

universe u v w t

private theorem discrepancy_eq : SplittingDiscrepancy.{u,w} := by
  intro L _ top weight U B A r I D E a e C hw hproper ha he
  have h : e - a = C + splittingContract (r top) (I top) (E top - D top) := by
    rw [he, ha, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_single top]
    · rw [hw, one_smul, one_smul, map_sub]
    · intro i _ hi
      rw [hproper i hi, sub_self]
    · exact fun ht => (ht (Finset.mem_univ top)).elim
  refine ⟨h, ?_, ?_⟩
  · intro hC htop
    apply sub_eq_zero.mp
    rw [h, hC, htop, sub_self, map_zero, add_zero]
  · intro heq htop
    rw [heq, sub_self, htop, sub_self, map_zero, add_zero] at h
    exact h.symm

private theorem contract_annihilates {U : Type u} [AddCommGroup U] [Module ℂ U]
    {A B : Tests.{u,v}} (s : U →ₗ[ℂ] ℂ) (c : A.Test →ₗ[ℂ] B.Q)
    (d : U ⊗[ℂ] Module.Dual ℂ B.Q) (x : A.Test) (hx : c x = 0) :
    splittingContract s c.dualMap d x = 0 := by
  induction d using TensorProduct.inductionOn with
  | tmul k y =>
    rw [splittingContract, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, LinearMap.smul_apply, LinearMap.dualMap_apply, hx, map_zero, smul_zero]
  | add d d' hd hd' => rw [map_add, LinearMap.add_apply, hd, hd', add_zero]

private theorem stable_extension : SplittingStableExtension.{u,v,w,t} := by
  intro P L _ V S K G _ _ KM M _ _ cut allowed k weight A B U c s D a hVS hk hc hcut hD hs ha
  have hker : A.kernel ≤ LinearMap.ker (a k) := by
    intro x hx
    rw [LinearMap.mem_ker, ha k hk, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [LinearMap.smul_apply, contract_annihilates (A := A) (B := B i) _ _ _ x
      (LinearMap.mem_ker.mp (hc i hx)), smul_zero]
  refine ⟨A.kernel.liftQ (a k) hker, ?_⟩
  intro k' hk' hconj
  have hfixed : a k' = a k := by
    rw [ha k' hk', ha k hk]
    apply Finset.sum_congr rfl
    intro i _
    have h1 := hs k' hk' i (fun v _ hv => hconj v hv)
    have h2 := hD k' hk' i (fun v hv => hcut k' hk' i v hv
      (hconj v (fun h => hv (hVS h))))
    rw [h1, h2]
  rw [hfixed]
  apply LinearMap.ext
  intro x
  exact (Submodule.liftQ_apply A.kernel (a k) (h := hker) x).symm

/-- The discrepancy identity and descent of stable functionals to a common
adjoint conjugacy class of levels. -/
theorem splittingExtension : SplittingExtensionStatement.{u,v,w,t} :=
  ⟨discrepancy_eq, stable_extension⟩

end Langlands.Stabilization.Descent
