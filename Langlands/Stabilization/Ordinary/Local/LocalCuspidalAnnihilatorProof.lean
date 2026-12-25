import Langlands.Stabilization.Ordinary.Local.LocalCuspidalAnnihilator
import Langlands.Endoscopy.Weighted.OrbitalSupportProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # A common cutoff for the constant terms -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Whittaker.BruhatCompatibleSupport

set_option autoImplicit false

universe u v s l

namespace Langlands.Stabilization.Ordinary.Local

private theorem dual_comap {A B : Tests.{u,v}} (C : A.Q →ₗ[ℂ] B.Q) (W : Submodule ℂ B.Q) :
    (W.comap C).dualAnnihilator = W.dualAnnihilator.map C.dualMap := by
  have hker : W.comap C = LinearMap.ker (W.mkQ.comp C) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [hker, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← W.range_dualMap_mkQ_eq, ← LinearMap.range_comp]
  rfl

theorem localCuspidalAnnihilator : LocalCuspidalAnnihilatorStatement.{u,v,s,l} := by
  classical
  intro A Y _ _ _ _ p P c L _ B q C hmatch N
  let W := fun j => vanishing (B j) (classFilter (q j) c)
  have heq : vanishing A (classFilter p c) ⊔ N = ⨅ j, (W j).comap (C j) := by
    apply le_antisymm
    · apply le_iInf
      intro j
      obtain ⟨m, hm, _, hd, hrow⟩ := hmatch j
      have hnear : RowsNear m (classFilter p c) (classFilter (q j) c) := by
        intro U hU
        obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
        filter_upwards [preimage_mem_comap (m := q j) hV] with k hk
        intro h i hi
        apply hVU
        change p i ∈ V
        rwa [hrow ⟨k, h⟩ i hi]
      apply sup_le
      · exact fun _ hx => hnear.transfer_vanishing hm hd hx
      · intro x hx
        have hzero := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx j)
        change C j x ∈ W j
        rw [hzero]
        exact (W j).zero_mem
    · intro x hx
      obtain ⟨f, rfl⟩ := P.onto x
      have hloc (j : L) : ∃ U ∈ 𝓝 c,
          ∀ k, q j k ∈ U → (B j).eval k (C j (P.test f)) = 0 := by
        have h : C j (P.test f) ∈ W j := (Submodule.mem_iInf _).mp hx j
        obtain ⟨U, hU, hsub⟩ := mem_comap.mp h
        exact ⟨U, hU, fun _ hk => hsub hk⟩
      choose U hU hzero using hloc
      obtain ⟨V, hV, hcV, hVU⟩ :=
        isTopologicalBasis_isClopen.mem_nhds_iff.mp (iInter_mem.mpr hU)
      let g := clopenCutoff (hV.preimage P.cont) f
      have hagree : P.test f - P.test g ∈ vanishing A (classFilter p c) := by
        rw [← map_sub]
        apply P.test_mem_vanishing
        intro x hx
        change f x - g x = 0
        exact sub_eq_zero.mpr (clopenCutoff_apply_of_mem (hV.preimage P.cont) f
          (x := x) (show P.π x ∈ V by rwa [hx])).symm
      refine Submodule.mem_sup.mpr ⟨_, hagree, P.test g, ?_, sub_add_cancel _ _⟩
      apply (Submodule.mem_iInf _).mpr
      intro j
      obtain ⟨m, hm, hdet, _, hrow⟩ := hmatch j
      apply LinearMap.mem_ker.mpr
      apply hdet.eq_of_eval_eq
      intro k
      rw [map_zero]
      have row (z : A.Q) : (B j).eval k.val (C j z) =
          ∑ i ∈ (m.coeff k).support, m.coeff k i * A.eval i z := by
        change (C j).dualMap ((B j).eval k.val) z = _
        rw [dualMap_eval hm k]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [row]
      by_cases hk : q j k.val ∈ V
      · rw [← hzero j k.val (Set.mem_iInter.mp (hVU hk) j), row]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hsub := P.fiber i (g - f) (fun y hy => by
          change g y - f y = 0
          exact sub_eq_zero.mpr (clopenCutoff_apply_of_mem (hV.preimage P.cont) f
            (x := y) (show P.π y ∈ V by rwa [hy, hrow k i hi])))
        rw [map_sub, map_sub, sub_eq_zero] at hsub
        rw [hsub]
      · apply Finset.sum_eq_zero
        intro i hi
        have h₀ := P.fiber i g (fun y hy =>
          clopenCutoff_apply_of_notMem (hV.preimage P.cont) f
            (x := y) (show P.π y ∉ V by rwa [hy, hrow k i hi]))
        rw [h₀, mul_zero]
  refine ⟨heq, ?_⟩
  unfold geometricAt
  rw [← Submodule.dualAnnihilator_sup_eq, heq, Subspace.dualAnnihilator_iInf_eq]
  exact iSup_congr fun j => dual_comap (C j) (W j)

end Langlands.Stabilization.Ordinary.Local
