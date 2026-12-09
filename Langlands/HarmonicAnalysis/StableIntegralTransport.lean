import Langlands.HarmonicAnalysis.StableIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Changes of variables for stabilized integrals -/

noncomputable section

open MeasureTheory

namespace Langlands.HarmonicAnalysis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X]
variable {μ : Measure X} {f : X → ℂ} {z : ℂ}

namespace HasStableIntegral

omit [IsTopologicalAddGroup X] in
/-- A measure-preserving additive homeomorphism which is a measurable embedding
preserves the stabilized integral. -/
theorem comp_continuousAddEquiv (hf : HasStableIntegral μ f z) (e : X ≃ₜ+ X)
    (hemb : MeasurableEmbedding e) (he : MeasurePreserving e μ μ) :
    HasStableIntegral μ (fun x => f (e x)) z := by
  obtain ⟨K, hK, hKf⟩ := hf
  let K' : OpenAddSubgroup X := K.comap (e : X →+ X) e.continuous
  have hK'set : (K' : Set X) = e.symm '' (K : Set X) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ K
      rwa [e.apply_symm_apply]
  refine ⟨K', ?_, fun L hL hKL => ?_⟩
  · rw [hK'set]
    exact hK.image e.symm.continuous
  let L' : OpenAddSubgroup X := L.comap (e.symm : X →+ X) e.symm.continuous
  have hL'set : (L' : Set X) = e '' (L : Set X) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e.symm (e y) ∈ L
      rwa [e.symm_apply_apply]
  have hL' : IsCompact (L' : Set X) := by
    rw [hL'set]
    exact hL.image e.continuous
  have hKL' : K ≤ L' := by
    intro k hk
    apply hKL
    change e (e.symm k) ∈ K
    rwa [e.apply_symm_apply]
  obtain ⟨hint, hval⟩ := hKf L' hL' hKL'
  have hpre : (L : Set X) = e ⁻¹' (L' : Set X) := by
    ext x
    change x ∈ L ↔ e.symm (e x) ∈ L
    rw [e.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rw [hpre]
    exact (he.integrableOn_comp_preimage hemb).mpr hint
  · rw [hpre, he.setIntegral_preimage_emb hemb]
    exact hval

/-- Translation by an element of some compact open subgroup preserves the stabilized
integral of a translation-invariant measure. -/
theorem comp_add_right [MeasurableAdd X] [μ.IsAddRightInvariant] (hf : HasStableIntegral μ f z) (b : X)
    (hb : ∃ M : OpenAddSubgroup X, IsCompact (M : Set X) ∧ b ∈ M) :
    HasStableIntegral μ (fun x => f (x + b)) z := by
  obtain ⟨K, hK, hKf⟩ := hf
  obtain ⟨M, hM, hbM⟩ := hb
  refine ⟨K ⊔ M, isCompact_sup_openAddSubgroup K M hK hM, fun L hL hKL => ?_⟩
  have hbL : b ∈ L := hKL ((le_sup_right : M ≤ K ⊔ M) hbM)
  obtain ⟨hint, hval⟩ := hKf L hL (le_sup_left.trans hKL)
  have hpre : (fun x => x + b) ⁻¹' (L : Set X) = L := by
    ext x
    exact L.add_mem_cancel_right hbL
  have hmp : MeasurePreserving (fun x => x + b) μ μ := measurePreserving_add_right μ b
  have hemb : MeasurableEmbedding (fun x => x + b) := measurableEmbedding_addRight b
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hint
  · rw [← hpre, hmp.setIntegral_preimage_emb hemb]
    exact hval

omit [IsTopologicalAddGroup X] in
/-- An integrable function supported in a compact open subgroup has its integral as
stabilized value. -/
theorem of_support_subset (hf : Integrable f μ) (K : OpenAddSubgroup X)
    (hK : IsCompact (K : Set X)) (hs : Function.support f ⊆ K) :
    HasStableIntegral μ f (∫ x, f x ∂μ) := by
  refine ⟨K, hK, fun L _ hKL => ⟨hf.integrableOn, ?_⟩⟩
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  by_contra h
  exact hx (hKL (hs h))

end HasStableIntegral

omit [MeasurableSpace X] in
/-- If every point lies in a compact open additive subgroup, then so does every
compact set. -/
theorem exists_compact_openAddSubgroup_superset
    (h : ∀ x : X, ∃ M : OpenAddSubgroup X, IsCompact (M : Set X) ∧ x ∈ M)
    {S : Set X} (hS : IsCompact S) :
    ∃ M : OpenAddSubgroup X, IsCompact (M : Set X) ∧ S ⊆ M := by
  refine hS.induction_on
    (p := fun t => ∃ M : OpenAddSubgroup X, IsCompact (M : Set X) ∧ t ⊆ M) ?_ ?_ ?_ ?_
  · obtain ⟨M, hM, -⟩ := h 0
    exact ⟨M, hM, Set.empty_subset _⟩
  · rintro s t hst ⟨M, hM, htM⟩
    exact ⟨M, hM, hst.trans htM⟩
  · rintro s t ⟨M, hM, hsM⟩ ⟨N, hN, htN⟩
    refine ⟨M ⊔ N, isCompact_sup_openAddSubgroup M N hM hN, Set.union_subset ?_ ?_⟩
    · exact hsM.trans (SetLike.coe_subset_coe.mpr le_sup_left)
    · exact htN.trans (SetLike.coe_subset_coe.mpr le_sup_right)
  · intro x _
    obtain ⟨M, hM, hxM⟩ := h x
    exact ⟨M, mem_nhdsWithin_of_mem_nhds (M.isOpen.mem_nhds hxM), M, hM, subset_rfl⟩

namespace HasStableIntegral

/-- If every point lies in a compact open additive subgroup, an integrable function
with compact support has its integral as stabilized value. -/
theorem of_hasCompactSupport
    (h : ∀ x : X, ∃ M : OpenAddSubgroup X, IsCompact (M : Set X) ∧ x ∈ M)
    (hf : Integrable f μ) (hs : HasCompactSupport f) :
    HasStableIntegral μ f (∫ x, f x ∂μ) := by
  obtain ⟨M, hM, hsM⟩ := exists_compact_openAddSubgroup_superset h hs
  exact of_support_subset hf M hM ((subset_tsupport f).trans hsM)

end HasStableIntegral

end Langlands.HarmonicAnalysis
