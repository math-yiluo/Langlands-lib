import Langlands.Covering.KaplanSzpruch.LocalSplittings
import Langlands.Global.SplitCoverLeftCosetProjection
import Mathlib.Topology.Covering.Quotient

/-! # Compact open sheets of finite central coverings -/

noncomputable section

open Set Filter Topology

namespace Langlands.Covering.KaplanSzpruch

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  {π : E →* G}

theorem locallyProfinite_of_localHomeomorph [T2Space E]
    (hG : Langlands.Topology.IsLocallyProfinite G) (hπ : IsLocalHomeomorph π) :
    Langlands.Topology.IsLocallyProfinite E := by
  refine ⟨inferInstance, fun x U hU => ?_⟩
  obtain ⟨e, hx, he⟩ := hπ x
  have hx' := e.map_source hx
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.symm.continuousAt hx') (by rwa [e.left_inv hx])
  obtain ⟨V, hxV, ho, hc, hsub⟩ := hG.2 (e x) _ (inter_mem (e.open_target.mem_nhds hx') hpre)
  have ht : V ⊆ e.target := hsub.trans inter_subset_left
  refine ⟨e.symm '' V, ⟨e x, hxV, e.left_inv hx⟩, e.symm.isOpen_image_of_subset_source ho ht,
    hc.image_of_continuousOn (e.continuousOn_symm.mono ht), ?_⟩
  exact image_subset_iff.mpr (hsub.trans inter_subset_right)

theorem exists_sheet (hπ : IsLocalHomeomorph π) :
    ∃ W ∈ 𝓝 (1 : E), IsOpen W ∧ InjOn π W := by
  obtain ⟨e, h, he⟩ := hπ 1
  exact ⟨e.source, e.open_source.mem_nhds h, e.open_source, he.symm ▸ e.injOn⟩

/-- Invert a subgroup of a single sheet onto its point image. -/
theorem lift_range_of_injOn (hπ : IsLocalHomeomorph π) (L : Subgroup E)
    {W : Set E} (ho : IsOpen W) (hinj : InjOn π W) (hL : (L : Set E) ⊆ W) :
    ∃ s : (π.comp L.subtype).range →* E, IsLift π _ s := by
  let f := π.comp L.subtype
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (hinj (hL x.property) (hL y.property) h)
  let e := MonoidHom.ofInjective hf
  let s := L.subtype.comp e.symm.toMonoidHom
  have hp (x : f.range) : π (s x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have he : IsOpenEmbedding (W.domRestrict π) :=
    (hπ.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      (fun x y h => Subtype.ext (hinj x.property y.property h))
  let t : f.range → W := fun x => ⟨s x, hL (e.symm x).property⟩
  have ht : Continuous t := by
    rw [he.isInducing.continuous_iff, show W.domRestrict π ∘ t = Subtype.val from funext hp]
    exact continuous_subtype_val
  have hct := continuous_subtype_val.comp ht
  exact ⟨s, hct, hp⟩

theorem localCoverProperties [IsTopologicalGroup E] [T2Space E]
    (hG : Langlands.Topology.IsLocallyProfinite G)
    (hs : Function.Surjective π) (hc : Continuous π) (ho : IsOpenMap π)
    (hf : (π.ker : Set E).Finite) (hz : π.ker ≤ Subgroup.center E) :
    LocalCoverProperties π := by
  have hcov : IsCoveringMap π :=
    ((ho.isQuotientMap hc hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      hf.isDiscrete).isCoveringMap
  have hl := hcov.isLocalHomeomorph
  have hE := locallyProfinite_of_localHomeomorph hG hl
  refine ⟨⟨hs, hl, hf, hz⟩, hcov, Global.isProperMap_groupHom_of_finiteKernel hc ho hs hf,
    hE, ?_, ?_⟩
  · intro H s hs'
    have heq : π ∘ s = Subtype.val := funext hs'.2
    refine ⟨IsEmbedding.of_comp hs'.1 hc (heq.symm ▸ IsEmbedding.subtypeVal), fun h => ?_⟩
    exact hl.isOpenEmbedding_of_comp (heq.symm ▸ h.isOpenEmbedding_subtypeVal) hs'.1
  · intro V hV
    obtain ⟨W, hW, hWo, hinj⟩ := exists_sheet hl
    obtain ⟨L, hL, hsub⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig E).mp hE
      |>.2 _ (inter_mem hW (hc.continuousAt (by rwa [map_one])))
    let H := (π.comp L.toSubgroup.subtype).range
    have he : (H : Set G) = π '' (L : Set E) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩
    refine ⟨H, he.symm ▸ ho _ L.isOpen, he.symm ▸ hL.image hc, ?_,
      lift_range_of_injOn hl _ hWo hinj (hsub.trans inter_subset_left)⟩
    rw [he]
    exact image_subset_iff.mpr (hsub.trans inter_subset_right)

end Langlands.Covering.KaplanSzpruch
