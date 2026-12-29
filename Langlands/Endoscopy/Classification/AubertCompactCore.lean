import Langlands.Endoscopy.Classification.AubertCounting

/-! # An intrinsic Haar normalization for finite extensions of tori -/

noncomputable section
open MeasureTheory TopologicalSpace
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open QuotientIntegration
universe u v

namespace Counting
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Elements contained in some compact subgroup. -/
def compactPart : Set G := {x | ∃ K : Subgroup G, IsCompact (K : Set G) ∧ x ∈ K}

/-- The compact subgroups together give a set on which to normalize Haar measure. -/
def HasCompactPart : Prop :=
  IsCompact (compactPart G) ∧ (interior (compactPart G)).Nonempty

variable {G} {L : Type v} [Group L] [TopologicalSpace L]

private theorem map_mem (f : G →* L) (hf : Continuous f) {x : G}
    (hx : x ∈ compactPart G) : f x ∈ compactPart L := by
  obtain ⟨K,hK,hx⟩ := hx
  exact ⟨K.map f, hK.image hf, x, hx, rfl⟩

theorem preimage_compactPart (e : G ≃ₜ* L) : e ⁻¹' compactPart L = compactPart G := by
  ext x
  constructor
  · intro hx
    have h : e.symm (e x) ∈ compactPart G :=
      map_mem e.symm.toMulEquiv.toMonoidHom e.symm.continuous (x := e x) hx
    rwa [e.symm_apply_apply] at h
  · exact map_mem e.toMulEquiv.toMonoidHom e.continuous

theorem HasCompactPart.of_equiv (e : G ≃ₜ* L) (h : HasCompactPart L) : HasCompactPart G := by
  unfold HasCompactPart
  rw [← preimage_compactPart e]
  refine ⟨e.toHomeomorph.isCompact_preimage.mpr h.1, ?_⟩
  exact (h.2.preimage e.surjective).mono
    (preimage_interior_subset_interior_preimage e.continuous)

theorem HasCompactPart.range (f : G →* L) (hf : Topology.IsEmbedding f)
    (h : HasCompactPart G) : HasCompactPart f.range := by
  let e : G ≃ₜ* f.range :=
    { toMulEquiv := MonoidHom.ofInjective hf.injective
      continuous_toFun := hf.continuous.subtype_mk _
      continuous_invFun := by
        apply hf.isInducing.continuous_iff.mpr
        change Continuous (fun x => f ((MonoidHom.ofInjective hf.injective).symm x))
        simp only [MonoidHom.apply_ofInjective_symm]
        exact continuous_subtype_val }
  exact HasCompactPart.of_equiv e.symm h

theorem HasCompactPart.of_greatest (K : Subgroup G) (hc : IsCompact (K : Set G))
    (ho : IsOpen (K : Set G)) (hk : ∀ J : Subgroup G, IsCompact (J : Set G) → J ≤ K) :
    HasCompactPart G := by
  have he : compactPart G = (K : Set G) := by
    ext x
    exact ⟨fun ⟨J,hJ,hx⟩ => hk J hJ hx, fun hx => ⟨K,hc,hx⟩⟩
  unfold HasCompactPart
  rw [he, ho.interior_eq]
  exact ⟨hc, 1, K.one_mem⟩

variable [IsTopologicalGroup G]

private theorem mul_mem (comm : ∀ x y : G, x * y = y * x) {x y : G}
    (hx : x ∈ compactPart G) (hy : y ∈ compactPart G) : x * y ∈ compactPart G := by
  obtain ⟨J,hJ,hx⟩ := hx
  obtain ⟨K,hK,hy⟩ := hy
  have : K.Normal := ⟨fun g hg a => by rw [comm a g, mul_inv_cancel_right]; exact hg⟩
  refine ⟨J ⊔ K, ?_, Subgroup.mem_sup_of_normal_right.mpr ⟨x,hx,y,hy,rfl⟩⟩
  have he : (↑(J ⊔ K) : Set G) = (fun p : G × G => p.1 * p.2) ''
      ((J : Set G) ×ˢ (K : Set G)) := by
    ext t
    rw [SetLike.mem_coe, Subgroup.mem_sup_of_normal_right]
    exact ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨(a,b),⟨ha,hb⟩,h⟩,
      fun ⟨p,hp,h⟩ => ⟨p.1,hp.1,p.2,hp.2,h⟩⟩
  rw [he]
  exact (hJ.prod hK).image continuous_mul

/-- In an abelian finite extension the compact part is a finite union of
translates of the compact part of the closed subgroup. -/
theorem HasCompactPart.of_finite (H : Subgroup G) [Finite (LeftQuotient H)]
    (hc : IsClosed (H : Set G)) (comm : ∀ x y : G, x * y = y * x)
    (h : HasCompactPart H) : HasCompactPart G := by
  classical
  have hf : Finite (G ⧸ H) := Finite.of_equiv (LeftQuotient H)
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have ho := H.isOpen_of_isClosed_of_finiteIndex hc
  have inc : Subtype.val '' compactPart H ⊆ compactPart G := by
    rintro _ ⟨a,ha,rfl⟩
    exact map_mem H.subtype continuous_subtype_val ha
  refine ⟨?_, ?_⟩
  · let q : compactPart G → G ⧸ H := fun x => (x.val : G ⧸ H)
    choose r hr using (fun i : Set.range q => i.property)
    have he : compactPart G = ⋃ i : Set.range q,
        (fun a : H => (r i).val * a.val) '' compactPart H := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        let i : Set.range q := ⟨q ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩⟩
        have hx' : (r i).val⁻¹ * x ∈ H := QuotientGroup.eq.mp (hr i)
        refine ⟨i, ⟨_,hx'⟩, ?_, mul_inv_cancel_left (r i).val x⟩
        obtain ⟨J,hJ,hj⟩ := (r i).property
        obtain ⟨K,hK,hk⟩ := mul_mem comm (x := (r i).val⁻¹) ⟨J,hJ,J.inv_mem hj⟩ hx
        exact ⟨K.subgroupOf H, hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK, hk⟩
      · rintro ⟨i,a,ha,rfl⟩
        exact mul_mem comm (r i).property (inc ⟨a,ha,rfl⟩)
    rw [he]
    exact isCompact_iUnion fun i => h.1.image (continuous_const.mul continuous_subtype_val)
  · have hsub := ho.isOpenMap_subtype_val _ (isOpen_interior (s := compactPart H))
    exact (h.2.image Subtype.val).mono (interior_maximal
      ((Set.image_mono interior_subset).trans inc) hsub)

variable [IsTopologicalGroup L] [T2Space L]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L]

/-- Haar measures giving the same mass to the compact part agree under
any topological group isomorphism. -/
theorem HasCompactPart.preserves (h : HasCompactPart L) (e : G ≃ₜ* L)
    (μ : Measure G) (ν : Measure L) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hμ : μ (compactPart G) = ν (compactPart L)) :
    MeasurePreserving e μ ν := by
  let K : PositiveCompacts L := ⟨⟨compactPart L, h.1⟩, h.2⟩
  have : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  refine ⟨e.continuous.measurable, ?_⟩
  have he : μ.map e (K : Set L) = ν (K : Set L) := by
    change μ.map e (compactPart L) = ν (compactPart L)
    have hm : Measurable (e : G → L) := e.continuous.measurable
    rw [Measure.map_apply hm h.1.measurableSet, preimage_compactPart, hμ]
  exact (Measure.haarMeasure_unique (μ.map e) K).trans
    ((congrArg (fun a : ENNReal => a • Measure.haarMeasure K) he).trans
      (Measure.haarMeasure_unique ν K).symm)

end Counting
end Langlands.Endoscopy.Classification.PrincipalCuts
