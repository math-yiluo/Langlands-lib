import Langlands.Endoscopy.Generic.TransverseVolume
import Langlands.Endoscopy.Generic.TransverseCoordinates
import Langlands.Endoscopy.Generic.RadicalUnimodularProof

/-! # Compact neighborhoods and transport of moving fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic.Transverse
open MeasureTheory MeasureTheory.Measure Metric Set BaseChange HarmonicAnalysis Filter
open scoped NNReal _root_.Topology

universe u
variable {F : Type} [NontriviallyNormedField F]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace F X]
  [NormedAddCommGroup Y] [NormedSpace F Y]

/-- Action on the two axes of an exponential chart, on the overlaps. -/
def Compatible (b : G →* G) (d : OpenPartialHomeomorph (X × Y) G) (k : G)
    (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y) : Prop :=
  b k = k ∧
  (∀ x, (x,0) ∈ d.source → (a x,0) ∈ d.source → d (a x,0) = MulAut.conj k (d (x,0))) ∧
  (∀ y, (0,y) ∈ d.source → (0,g y) ∈ d.source → d (0,g y) = MulAut.conj k (d (0,y)))

variable {θ b : G →* G} {s : G} {q d r : OpenPartialHomeomorph (X × Y) G}
  {U : Set X} {V : Set Y}

/-- The two product formulas, restricted to a box in the ordinary chart. -/
private def Formulas (b : G →* G) (s : G) (q d r : OpenPartialHomeomorph (X × Y) G)
    (U : Set X) (V : Set Y) : Prop :=
  0 ∈ U ∧ 0 ∈ V ∧ U ×ˢ V ⊆ d.source ∧ ∀ x ∈ U, ∀ y ∈ V,
    q (x,y) = d (x,0) * d (0,y) * (b (d (x,0)))⁻¹ ∧
    r (x,y) = MulAut.conj s (d (x,0) * d (0,y))

private theorem covariance (hb : ∀ k, θ (MulAut.conj s k) = b k) (hf : Formulas b s q d r U V)
    {k : G} {a : X ≃ₗ[F] X} {g : Y ≃ₗ[F] Y} (hk : Compatible b d k a g)
    (x : X) (hx : x ∈ U) (hax : a x ∈ U) (y : Y) (hy : y ∈ V) (hgy : g y ∈ V) :
    twistedConjugationHomeomorph θ (MulAut.conj s k) (s * q (x,y)) = s * q (a x,g y) := by
  obtain ⟨hx0,hy0,hs,h⟩ := hf
  rw [twistedConjugationHomeomorph_apply,hb,hk.1,(h x hx y hy).1,(h _ hax _ hgy).1,
    hk.2.1 x (hs ⟨hx,hy0⟩) (hs ⟨hax,hy0⟩), hk.2.2 y (hs ⟨hx0,hy⟩) (hs ⟨hx0,hgy⟩)]
  simp only [MulAut.conj_apply,map_mul,map_inv,hk.1]
  group

private theorem orbit (hb : ∀ k, θ (MulAut.conj s k) = b k) (hf : Formulas b s q d r U V)
    (hd : d 0 = 1) {k : G} {a : X ≃ₗ[F] X} {g : Y ≃ₗ[F] Y} (hk : Compatible b d k a g)
    (x : X) (hx : x ∈ U) (y : Y) (hy : y ∈ V) (hgy : g y ∈ V) :
    twistedConjugationHomeomorph θ (MulAut.conj s (d (x,0) * k)) (s * q (0,y)) =
      s * q (x,g y) := by
  obtain ⟨hx0,hy0,hs,h⟩ := hf
  change d (0,0) = 1 at hd
  rw [twistedConjugationHomeomorph_apply,hb,map_mul b,hk.1,(h _ hx0 y hy).1,hd,
    (h x hx _ hgy).1,hk.2.2 y (hs ⟨hx0,hy⟩) (hs ⟨hx0,hgy⟩),map_one]
  simp only [MulAut.conj_apply]
  group

section Volume
variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F X]
  [IsModuleTopology F X] [MeasurableSpace X] [BorelSpace X]

private theorem volume (dx : Measure X) [dx.IsAddHaarMeasure] (a : X ≃ₗ[F] X)
    (ha : (LinearEquiv.det a) ^ 2 = 1) (hU : IsCompact U) : dx U = dx (a '' U) := by
  have hs : distribHaarChar F (LinearEquiv.det a) = 1 := by
    have hh := congrArg (distribHaarChar F) ha
    rw [map_pow, map_one, sq, ← one_mul (1 : ℝ≥0)] at hh
    apply NNReal.eq
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    exact_mod_cast hh
  have hc : Continuous a := IsModuleTopology.continuous_of_linearMap a.toLinearMap
  have ht := congrArg (fun m : Measure X => m (a '' U)) (map_linearEquiv_addHaar dx a)
  change dx.map a (a '' U) = (_ • dx) (a '' U) at ht
  rw [Measure.map_apply hc.measurable (hU.image hc).measurableSet,
    preimage_image_eq _ a.injective, hs, inv_one, one_smul] at ht
  exact ht

private theorem transport (hb : ∀ k, θ (MulAut.conj s k) = b k) (hf : Formulas b s q d r U V)
    (dx : Measure X) [dx.IsAddHaarMeasure] (hUc : IsCompact U) (hUo : IsOpen U)
    {k : G} {a : X ≃ₗ[F] X} {g : Y ≃ₗ[F] Y} (hk : Compatible b d k a g)
    (ha : (LinearEquiv.det a) ^ 2 = 1) {V₀ : Set Y} (hV₀ : V₀ ⊆ V) (hg : MapsTo g V₀ V) :
    TransportsFibers θ (fun z => s * q z) dx U V V₀ (MulAut.conj s k) g := by
  let A := U ∩ a ⁻¹' U
  have h0 : 0 ∈ A := ⟨hf.1,show a 0 ∈ U by rw [map_zero]; exact hf.1⟩
  have hc : Continuous a := IsModuleTopology.continuous_of_linearMap a.toLinearMap
  have hi : Continuous a.symm := IsModuleTopology.continuous_of_linearMap a.symm.toLinearMap
  have ho : IsOpenMap a := (show X ≃ₜ X from
    { a.toEquiv with continuous_toFun := hc, continuous_invFun := hi }).isOpenMap
  have hAc : IsCompact A := hUc.inter_right (hUc.isClosed.preimage hc)
  have hAo : IsOpen A := hUo.inter (hUo.preimage hc)
  refine ⟨hV₀,hg,A,a '' A,⟨0,h0⟩,hAc,hAo,inter_subset_left,⟨a 0,mem_image_of_mem a h0⟩,
    hAc.image hc,ho _ hAo,image_subset_iff.mpr inter_subset_right,volume dx a ha hAc,?_⟩
  intro y hy
  rw [image_image,image_image]
  exact image_congr fun x hx => covariance hb hf hk x hx.1 hx.2 y (hV₀ hy) (hg hy)

end Volume

section Construction
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace G] [BorelSpace G]

omit [BorelSpace X] [BorelSpace Y] [BorelSpace G] in
private theorem compactBox (hb : ∀ k, θ (MulAut.conj s k) = b k) (hf : Formulas b s q d r U V)
    (hd : d 0 = 1) (hUc : IsCompact U) (hUo : IsOpen U) (hVc : IsCompact V) (hVo : IsOpen V)
    (hs : U ×ˢ V ⊆ r.source) (P : OpenSubgroup G) (hP : (P : Set G) = r '' (U ×ˢ V))
    (dg : Measure G) (dx : Measure X) (dy : Measure Y)
    (hm : Measure.map (fun z => s * q z) ((dx.restrict U).prod (dy.restrict V)) =
      dg.restrict ((fun z => s * q z) '' (U ×ˢ V)))
    (ν : Measure P) (hν : IsProbabilityMeasure ν) (hν' : ν.IsMulRightInvariant)
    (hπ : ν.map (fun p => (r.symm p.val).1) = dx.restrict U)
    (hact : ∀ v ∈ V, ∃ (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y),
      Compatible b d (d (0,v)) a g ∧ MapsTo a U U ∧ MapsTo g V V) :
    CompactTwistedBox θ (fun z => s * q z) dg dx dy U V P := by
  have h0 := hf.1
  have h0' := hf.2.1
  have hr (x : X) (hx : x ∈ U) (y : Y) (hy : y ∈ V) : r (x,y) ∈ P := by
    rw [← SetLike.mem_coe,hP]
    exact mem_image_of_mem r (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)
  have hi (p : P) : r.symm p.val ∈ U ×ˢ V ∧ p.val ∈ r.target := by
    have h := p.property
    rw [← SetLike.mem_coe,hP] at h
    obtain ⟨z,hz,hze⟩ := h
    rw [← hze,r.left_inv (hs hz)]
    exact ⟨hz,r.map_source (hs hz)⟩
  let l : P → X × Y := fun p => r.symm p.val
  have hl : Continuous l := r.continuousOn_symm.comp_continuous continuous_subtype_val fun p => (hi p).2
  let τ : P → P := fun p => ⟨r (0,(l p).2),hr _ h0 _ (hi p).1.2⟩
  have hτ : Continuous τ := Continuous.subtype_mk (r.continuousOn.comp_continuous
    (continuous_const.prodMk hl.snd) fun p => hs ⟨h0,(hi p).1.2⟩) _
  refine ⟨hUc,hUo,h0,hVc,hVo,h0',hm,?_,?_,fun p => (l p).1,τ,ν,hl.fst,hτ,hν,hν',hπ,
    fun p => (hi p).1.1,?_⟩
  · rw [hP]; exact (hUc.prod hVc).image_of_continuousOn (r.continuousOn.mono hs)
  · intro x hx
    refine ⟨⟨r (x,0),hr _ hx _ h0'⟩,fun y hy => ?_⟩
    change twistedConjugationHomeomorph θ (r (x,0)) (s * q (0,y)) = s * q (x,y)
    change d (0,0) = 1 at hd
    rw [(hf.2.2.2 x hx 0 h0').2,hd,mul_one,twistedConjugationHomeomorph_apply,hb,
      (hf.2.2.2 0 h0 y hy).1,(hf.2.2.2 x hx y hy).1,hd,map_one,MulAut.conj_apply]
    group
  · intro p x hx y hy
    have h1 : (l p).1 ∈ U := (hi p).1.1
    have h2 : (l p).2 ∈ V := (hi p).1.2
    obtain ⟨a,g,hk,ha,hg⟩ := hact _ h2
    refine ⟨a x,ha hx,g y,hg hy,?_,?_⟩
    · have he : (τ p).val = MulAut.conj s (d (0,(l p).2)) := by
        change d (0,0) = 1 at hd
        change r (0,(l p).2) = _
        rw [(hf.2.2.2 0 h0 _ h2).2,hd,one_mul]
      rw [he]
      exact covariance hb hf hk x hx (ha hx) y hy (hg hy)
    · have he : p.val = MulAut.conj s (d ((l p).1,0) * d (0,(l p).2)) :=
        (r.right_inv (hi p).2).symm.trans (hf.2.2.2 _ h1 _ h2).2
      exact he.symm ▸ orbit hb hf hd hk _ h1 y hy (hg hy)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F X]
  [IsModuleTopology F X] [ProperSpace X] [IsUltrametricDist X]
  [ProperSpace Y] [IsUltrametricDist Y] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G]

/-- Shrink to a single product of closed balls on which both charts have
constant density, the second image is a subgroup, and the fixed directions
act on the box. The transport conclusion also applies to large symmetries
on the overlap of their domains. -/
theorem boxes (hb : ∀ k, θ (MulAut.conj s k) = b k) (hd : ChartAddition F d)
    (hq : ChartAddition F q) (hr : ChartAddition F r)
    (hf : ∀ᶠ z : X × Y in 𝓝 0, q z = d (z.1,0) * d (0,z.2) * (b (d (z.1,0)))⁻¹ ∧
      r z = MulAut.conj s (d (z.1,0) * d (0,z.2)))
    (hact : ∀ᶠ v in 𝓝 (0 : Y), ∃ (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y),
      Compatible b d (d (0,v)) a g ∧ (∀ x, ‖a x‖ ≤ ‖x‖) ∧ ∀ y, ‖g y‖ ≤ ‖y‖)
    (dg : Measure G) [dg.IsHaarMeasure] (O : Set G) (hO : O ∈ 𝓝 1) :
    ∃ (dx : AdditiveHaarMeasure X) (dy : AdditiveHaarMeasure Y) (U : Set X) (V : Set Y)
      (P : OpenSubgroup G), U ×ˢ V ⊆ q.source ∧ (P : Set G) ⊆ O ∧
      CompactTwistedBox θ (fun z => s * q z) dg dx.measure dy.measure U V P ∧
      (∀ y ∈ V, MulAut.conj s (d (0,y)) ∈ P) ∧
      ∀ (k : G) (a : X ≃ₗ[F] X) (g : Y ≃ₗ[F] Y), Compatible b d k a g →
        (LinearEquiv.det a) ^ 2 = 1 → ∀ V₀ ⊆ V, MapsTo g V₀ V →
        TransportsFibers θ (fun z => s * q z) dx.measure U V V₀ (MulAut.conj s k) g := by
  obtain ⟨W,hW,hWq,hWr,hμ⟩ := measures hq hr dg s
  have hro : r ⁻¹' O ∈ 𝓝 0 := (r.continuousAt hr.1) (by rw [hr.2.1]; exact hO)
  have hsmall := inter_mem hW (inter_mem hro (inter_mem (d.open_source.mem_nhds hd.1) hf))
  obtain ⟨t,ht,⟨P,hP⟩,hs,hv⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin)
    ((subgroup hr).and (((eventually_closedBall_subset hsmall).filter_mono nhdsWithin_le_nhds).and
    ((eventually_closedBall_subset hact).filter_mono nhdsWithin_le_nhds)))).exists
  change 0 < t at ht
  let U := closedBall (0 : X) t
  let V := closedBall (0 : Y) t
  have hUV : U ×ˢ V = closedBall (0 : X × Y) t := closedBall_prod_same _ _ _
  rw [← hUV] at hP hs
  have hU := isCompact_closedBall (0 : X) t
  have hV := isCompact_closedBall (0 : Y) t
  have ho := IsUltrametricDist.isOpen_closedBall (0 : X) ht.ne'
  have ho' := IsUltrametricDist.isOpen_closedBall (0 : Y) ht.ne'
  have h0 : 0 ∈ U := mem_closedBall_self ht.le
  have h0' : 0 ∈ V := mem_closedBall_self ht.le
  have hsub : U ×ˢ V ⊆ W := hs.trans inter_subset_left
  have hfor : Formulas b s q d r U V :=
    ⟨h0,h0',fun _ hz => (hs hz).2.2.1, fun x hx y hy => (hs (a := (x,y)) ⟨hx,hy⟩).2.2.2⟩
  obtain ⟨dx,dy,ν,hm,hν,hν',hπ⟩ := hμ U hU ho h0 V hV ho' h0' hsub P hP
  refine ⟨dx,dy,U,V,P,hsub.trans hWq,?_,?_,?_,
    fun _ _ _ hk ha _ hV₀ hg => transport hb hfor dx.measure hU ho hk ha hV₀ hg⟩
  · rw [hP]; exact image_subset_iff.mpr fun _ hz => (hs hz).2.1
  · refine compactBox (F := F) hb hfor hd.2.1 hU ho hV ho' (hsub.trans hWr) P hP dg dx.measure dy.measure
      hm ν hν hν' hπ ?_
    intro v hv'
    obtain ⟨a,g,hk,ha,hg⟩ := hv hv'
    refine ⟨a,g,hk,fun x hx => ?_,fun y hy => ?_⟩
    · simp only [U,mem_closedBall,dist_zero_right] at hx ⊢
      exact (ha x).trans hx
    · simp only [V,mem_closedBall,dist_zero_right] at hy ⊢
      exact (hg y).trans hy
  · intro y hy
    rw [← SetLike.mem_coe,hP]
    refine ⟨(0,y),⟨h0,hy⟩,?_⟩
    rw [(hfor.2.2.2 0 h0 y hy).2, show d (0,0) = 1 from hd.2.1,one_mul]

end Construction
end Langlands.Endoscopy.Generic.Transverse
