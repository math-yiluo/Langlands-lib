import Langlands.Endoscopy.Cover.SplitQuotient
import Mathlib.Topology.Maps.Proper.Basic

/-! # Topology and recovery of an extension from a normal lift -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory Topology
open scoped Pointwise

universe u v w r s

variable {K : Type u} {A : Type v} {H : Type w} {U : Type r} {G : Type s}
  [Group K] [Group A] [Group H] [Group U] [Group G]
  (D : GroupExtension K A H) (R : GroupExtension U H G)
  (i : U →* A) [i.range.Normal] (hi : D.rightHom.comp i = R.inl)

private theorem recover_bijective : Function.Bijective (recoverCover D R i hi) := by
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro a ha
    have hq : QuotientGroup.mk' i.range a = 1 :=
      congrArg (pullbackFst (splitProjection D R i hi) R.rightHom) ha
    have hp : D.rightHom a = 1 :=
      congrArg (pullbackSnd (splitProjection D R i hi) R.rightHom) ha
    obtain ⟨u, rfl⟩ := (QuotientGroup.eq_one_iff _).mp hq
    have hu : u = 1 := R.inl_injective (by
      rw [← hi, MonoidHom.comp_apply, hp, map_one])
    rw [hu, map_one]
  · rintro ⟨⟨q,h⟩,hh⟩
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective i.range q
    change R.rightHom (D.rightHom a) = R.rightHom h at hh
    have hm : (D.rightHom a)⁻¹ * h ∈ R.inl.range := by
      rw [R.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hh, inv_mul_cancel]
    obtain ⟨u,hu⟩ := hm
    refine ⟨a * i u, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change QuotientGroup.mk' i.range (a * i u) = QuotientGroup.mk' i.range a
      have he : QuotientGroup.mk' i.range (i u) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
      rw [map_mul, he, mul_one]
    · change D.rightHom (a * i u) = h
      rw [map_mul, show D.rightHom (i u) = R.inl u from DFunLike.congr_fun hi u,
        hu, mul_inv_cancel_left]

private theorem split_central (h : D.inl.range ≤ Subgroup.center A) :
    (splitQuotientExtension D R i hi).inl.range ≤ Subgroup.center _ := by
  rintro _ ⟨k,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective i.range z
  change QuotientGroup.mk' i.range a * QuotientGroup.mk' i.range (D.inl k) =
    QuotientGroup.mk' i.range (D.inl k) * QuotientGroup.mk' i.range a
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (h ⟨k,rfl⟩) a]

/-- A topological extension with compact kernel has proper projection. -/
theorem compactKernel_proper [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace H]
    [IsTopologicalGroup A] [CompactSpace K] (h : TopologicalGroup.IsSES D.inl D.rightHom) :
    IsProperMap D.rightHom := by
  have hk : IsCompact (D.rightHom.ker : Set A) := by
    rw [← D.range_inl_eq_ker_rightHom]
    exact isCompact_range h.isClosedEmbedding.continuous
  have hs (B : Set A) : D.rightHom ⁻¹' (D.rightHom '' B) = B * (D.rightHom.ker : Set A) := by
    ext a
    constructor
    · rintro ⟨b,hb,he⟩
      refine ⟨b,hb,b⁻¹ * a,?_,mul_inv_cancel_left b a⟩
      change D.rightHom (b⁻¹ * a) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    · rintro ⟨b,hb,k,hk,rfl⟩
      refine ⟨b,hb,?_⟩
      rw [map_mul, show D.rightHom k = 1 from hk, mul_one]
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.isOpenQuotientMap.continuous, ?_, ?_⟩
  · intro B hB
    rw [← h.isOpenQuotientMap.isQuotientMap.isClosed_preimage, hs]
    exact hB.mul_right_of_isCompact hk
  · intro y
    obtain ⟨a,rfl⟩ := D.rightHom_surjective y
    rw [← Set.image_singleton, hs]
    exact isCompact_singleton.mul hk

/-- Descent by a lifted normal subgroup and topological pullback recovery. -/
theorem splitQuotient : SplitQuotientStatement.{u,v,w,r,s} := by
  intro K A H U G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D R hc hD hR i _ hi hci
  have hproper : IsProperMap i := by
    apply isProperMap_of_comp_of_t2 hci hD.isOpenQuotientMap.continuous
    change IsProperMap (D.rightHom.comp i)
    rw [hi]
    exact hR.isClosedEmbedding.isProperMap
  have hclosed : IsClosed (i.range : Set A) := hproper.isClosedMap.isClosed_range
  have ht : T2Space (SplitQuotient i) := inferInstance
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := i.range)
  let E := splitQuotientExtension D R i hi
  have hπ : IsOpenQuotientMap E.rightHom :=
    hq.of_comp_iff.mp (hR.isOpenQuotientMap.comp hD.isOpenQuotientMap)
  have hι : Continuous E.inl := hq.continuous.comp hD.isClosedEmbedding.continuous
  have hbij := recover_bijective D R i hi
  refine ⟨inferInstance, ht, inferInstance, split_central D R i hi hc,
    ⟨hι.isClosedEmbedding E.inl_injective, hπ,
      MonoidHom.mulExact_iff.mpr E.range_inl_eq_ker_rightHom.symm⟩, hbij, ?_⟩
  have hr : Continuous (recoverCover D R i hi) :=
    (hq.continuous.prodMk hD.isOpenQuotientMap.continuous).subtype_mk _
  have hp : IsProperMap (recoverCover D R i hi) :=
    isProperMap_of_comp_of_t2 hr (continuous_snd.comp continuous_subtype_val)
      (compactKernel_proper D hD)
  exact ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hr hp.isClosedMap).isOpenQuotientMap

end Langlands.Endoscopy.Cover
