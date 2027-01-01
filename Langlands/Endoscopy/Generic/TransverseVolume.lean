import Langlands.Endoscopy.Generic.ProductDensityProof
import Langlands.Endoscopy.Generic.SemisimpleTwistedChart

/-! # Haar measures and product balls in strict charts -/

noncomputable section
namespace Langlands.Endoscopy.Generic.Transverse
open MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace HarmonicAnalysis Filter
open scoped NNReal ENNReal _root_.Topology
open private Langlands.Endoscopy.Generic.normalizeChart from Langlands.Endoscopy.Generic.ProductDensityProof
open private Langlands.Endoscopy.Generic.inverse_mem from Langlands.Endoscopy.Generic.ChartVolumeProof

universe g
variable {F : Type} [NontriviallyNormedField F]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E] [ProperSpace E]

/-- Small closed balls become open subgroups in the group chart. -/
theorem subgroup {e : OpenPartialHomeomorph E G} (he : ChartAddition F e) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ P : OpenSubgroup G, (P : Set G) = e '' closedBall 0 r := by
  let f := fun p : E × E => e.symm (e p.1 * e p.2) - (p.1 + p.2)
  obtain ⟨W, hW, hw⟩ := he.2.2.approximates_deriv_on_nhds (Or.inr (zero_lt_one : (0 : ℝ≥0) < 1))
  have hl : LipschitzOnWith 1 f W := by
    rw [← sub_zero f]
    exact hw.lipschitzOnWith
  have hc : ContinuousAt e (0 : E) := e.continuousAt he.1
  have hm : ContinuousAt (fun p : E × E => e p.1 * e p.2) 0 :=
    (hc.comp (f := Prod.fst) (x := (0 : E × E)) continuousAt_fst).mul
      (hc.comp (f := Prod.snd) (x := (0 : E × E)) continuousAt_snd)
  have ht : {p : E × E | e p.1 * e p.2 ∈ e.target} ∈ 𝓝 0 := by
    apply hm.tendsto
    apply e.open_target.mem_nhds
    simpa only [Prod.fst_zero, Prod.snd_zero, he.2.1, mul_one] using e.map_source he.1
  have hf : f 0 = 0 := by simp [f, he.2.1, show e.symm 1 = 0 by rw [← he.2.1,e.left_inv he.1]]
  filter_upwards [self_mem_nhdsWithin,
    (eventually_closedBall_subset (e.open_source.mem_nhds he.1)).filter_mono nhdsWithin_le_nhds,
    (eventually_closedBall_subset (inter_mem hW ht)).filter_mono nhdsWithin_le_nhds] with r hr hs hp
  have hr : 0 < r := hr
  let B := closedBall (0 : E) r
  have hC := (isCompact_closedBall (0 : E) r).image_of_continuousOn (e.continuousOn.mono hs)
  have hO := e.isOpen_image_of_subset_source (IsUltrametricDist.isOpen_closedBall _ hr.ne') hs
  have h₁ : (1 : G) ∈ e '' B := ⟨0, mem_closedBall_self hr.le, he.2.1⟩
  have hprod : ∀ a ∈ e '' B, ∀ b ∈ e '' B, a * b ∈ e '' B := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hxy : (x,y) ∈ closedBall (0 : E × E) r := by
      rw [mem_closedBall, Prod.dist_eq]; exact max_le hx hy
    refine ⟨_, ?_, e.right_inv (hp hxy).2⟩
    have h := hl.dist_le_mul (x,y) (hp hxy).1 0 (mem_of_mem_nhds hW)
    rw [hf, NNReal.coe_one, one_mul] at h
    have hf' : ‖f (x,y)‖ ≤ r := by rw [← dist_zero_right]; exact h.trans hxy
    rw [show e.symm (e x * e y) = f (x,y) + (x + y) from (sub_add_cancel _ _).symm,
      mem_closedBall, dist_zero_right]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le hf'
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [← dist_zero_right, ← dist_zero_right y]; exact max_le hx hy
  exact ⟨⟨{ carrier := e '' B, mul_mem' := fun ha hb => hprod _ ha _ hb, one_mem' := h₁,
            inv_mem' := fun ha => Langlands.Endoscopy.Generic.inverse_mem hC h₁ hprod ha }, hO⟩, rfl⟩

variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace E] [BorelSpace E]

/-- Haar density on a neighborhood gives equality of restricted measures. -/
theorem density {e : OpenPartialHomeomorph E G} (he : ChartAddition F e)
    (dg : Measure G) [dg.IsHaarMeasure] :
    ∃ μ : Measure E, μ.IsAddHaarMeasure ∧ ∃ W ∈ 𝓝 (0 : E), W ⊆ e.source ∧
      ∀ B ⊆ W, IsCompact B → (μ.restrict B).map e = dg.restrict (e '' B) := by
  obtain ⟨μ, hμ, -, U, hU, h⟩ := Langlands.Endoscopy.Generic.normalizeChart e dg he.1
    (chartVolume e he.1 he.2.1 he.2.2)
  refine ⟨μ,hμ,U ∩ e.source,inter_mem hU (e.open_source.mem_nhds he.1), inter_subset_right,
    fun B hB hC => ?_⟩
  have hc := e.continuousOn.mono (hB.trans inter_subset_right)
  have hfin : IsFiniteMeasure (μ.restrict B) := ⟨by rw [restrict_apply_univ]; exact hC.measure_lt_top⟩
  have heq (A : Set G) (hA : IsClosed A) : (μ.restrict B).map e A = dg.restrict (e '' B) A := by
    rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hC.measurableSet) hA.measurableSet,
      Measure.restrict_apply' hC.measurableSet, restrict_apply hA.measurableSet, inter_comm]
    rw [← h _ (inter_subset_left.trans (hB.trans inter_subset_left))
      (hC.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hC.isClosed hA) inter_subset_left),
      image_inter_preimage, inter_comm]
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed heq (heq _ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := G), borel_eq_generateFrom_isClosed]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace F X] [IsUltrametricDist X]
  [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace F Y] [IsUltrametricDist Y]
  [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Pushing normalized Haar on the subgroup through the inverse chart and projecting. -/
private theorem marginal {r : OpenPartialHomeomorph (X × Y) G} (P : OpenSubgroup G)
    {U : Set X} {V : Set Y} (hc : IsCompact (U ×ˢ V))
    (hs : U ×ˢ V ⊆ r.source) (hP : (P : Set G) = r '' (U ×ˢ V))
    (α : Measure G) [α.IsHaarMeasure] (dx : Measure X) (dy : Measure Y)
    [dx.IsAddHaarMeasure] [dy.IsAddHaarMeasure] (hx : dx U = 1) (hy : dy V = 1)
    (h : ((dx.prod dy).restrict (U ×ˢ V)).map r = α.restrict (P : Set G)) :
    ∃ ν : Measure P, IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
      ν.map (fun p => (r.symm p.val).1) = dx.restrict U := by
  let ν : Measure P := α.comap Subtype.val
  have hν : ν.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) α
    (f := P.toSubgroup.subtype) P.isOpen.isOpenEmbedding_subtypeVal
  have hv : ν.map Subtype.val = α.restrict (P : Set G) :=
    map_comap_subtype_coe P.isOpen.measurableSet α
  have hp : Continuous (fun p : P => (r.symm p.val).1) := by
    apply Continuous.fst
    exact r.continuousOn_symm.comp_continuous continuous_subtype_val fun p => by
      have hp := p.property
      change p.val ∈ (P : Set G) at hp
      rw [hP] at hp
      obtain ⟨z,hz,h⟩ := hp
      exact h ▸ r.map_source (hs hz)
  have hr := (r.continuousOn.mono hs).aemeasurable (μ := dx.prod dy) hc.measurableSet
  have hi : ν.map (fun p => (r.symm p.val).1) = dx.restrict U := by
    have hsym : AEMeasurable (fun a => (r.symm a).1) (ν.map Subtype.val) := by
      rw [hv]
      refine (r.continuousOn_symm.fst.mono ?_).aemeasurable P.isOpen.measurableSet
      rw [hP]
      exact image_subset_iff.mpr fun z hz => r.map_source (hs hz)
    change ν.map ((fun a => (r.symm a).1) ∘ Subtype.val) = _
    rw [← hsym.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable, hv, ← h]
    rw [hv, ← h] at hsym
    rw [hsym.map_map_of_aemeasurable hr]
    have heq : ((fun a => (r.symm a).1) ∘ r) =ᵐ[(dx.prod dy).restrict (U ×ˢ V)] Prod.fst := by
      filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
      exact congrArg Prod.fst (r.left_inv (hs hz))
    rw [Measure.map_congr heq, ← Measure.prod_restrict, Measure.map_fst_prod,
      restrict_apply_univ, hy, one_smul]
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h1 := congrArg (fun μ : Measure X => μ univ) hi
    simpa only [map_apply hp.measurable MeasurableSet.univ,preimage_univ,restrict_apply_univ,hx] using h1
  have : CompactSpace P := isCompact_iff_compactSpace.mp
    (show IsCompact (P : Set G) by rw [hP]; exact hc.image_of_continuousOn (r.continuousOn.mono hs))
  have : IsTopologicalGroup P := inferInstanceAs (IsTopologicalGroup P.toSubgroup)
  refine ⟨ν,hprob,⟨fun g => ?_⟩,hi⟩
  have : IsProbabilityMeasure (ν.map (· * g)) := (Measure.isProbabilityMeasure_map_iff
    (measurable_mul_const g).aemeasurable).mpr hprob
  exact isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The two group charts may have different densities. Put unit mass on the
moving ball and absorb the density of the twisted chart in the other factor. -/
theorem measures {q r : OpenPartialHomeomorph (X × Y) G}
    (hq : ChartAddition F q) (hr : ChartAddition F r) (dg : Measure G) [dg.IsHaarMeasure] (s : G) :
    ∃ W ∈ 𝓝 (0 : X × Y), W ⊆ q.source ∧ W ⊆ r.source ∧
    ∀ U : Set X, IsCompact U → IsOpen U → 0 ∈ U →
    ∀ V : Set Y, IsCompact V → IsOpen V → 0 ∈ V → U ×ˢ V ⊆ W →
    ∀ P : OpenSubgroup G, (P : Set G) = r '' (U ×ˢ V) →
    ∃ (dx : AdditiveHaarMeasure X) (dy : AdditiveHaarMeasure Y) (ν : Measure P),
      Measure.map (fun z => s * q z) ((dx.measure.restrict U).prod (dy.measure.restrict V)) =
        dg.restrict ((fun z => s * q z) '' (U ×ˢ V)) ∧
      IsProbabilityMeasure ν ∧ ν.IsMulRightInvariant ∧
      ν.map (fun p => (r.symm p.val).1) = dx.measure.restrict U := by
  obtain ⟨μ,hμ,W,hW,hs,h⟩ := density hq dg
  obtain ⟨ω,hω,D,hD,hd,h'⟩ := density hr dg
  refine ⟨W ∩ D, inter_mem hW hD, inter_subset_left.trans hs, inter_subset_right.trans hd, ?_⟩
  intro U hc ho hu V hc' ho' hv hUV P hP
  let dx := normalizedAdditiveHaar X (⟨⟨U,hc⟩, by rw [ho.interior_eq]; exact ⟨0,hu⟩⟩ : PositiveCompacts X)
  let dy := normalizedAdditiveHaar Y (⟨⟨V,hc'⟩, by rw [ho'.interior_eq]; exact ⟨0,hv⟩⟩ : PositiveCompacts Y)
  let m := dx.measure.prod dy.measure
  let c := addHaarScalarFactor m ω
  let b := addHaarScalarFactor μ m
  have hα : (c • dg).IsHaarMeasure := IsHaarMeasure.nnreal_smul dg
    (addHaarScalarFactor_pos_of_isAddHaarMeasure m ω).ne'
  have hβ : (b • dy.measure).IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul dy.measure
    (addHaarScalarFactor_pos_of_isAddHaarMeasure μ m).ne'
  have hm : m = c • ω := isAddLeftInvariant_eq_smul _ _
  have hn : μ = b • m := isAddLeftInvariant_eq_smul _ _
  have hU := hUV.trans inter_subset_left
  have hV := hUV.trans inter_subset_right
  have hr' : (m.restrict (U ×ˢ V)).map r = (c • dg).restrict (P : Set G) := by
    rw [hm, restrict_smul, Measure.map_smul c ((r.continuousOn.mono (hV.trans hd)).aemeasurable (μ := ω)
      (hc.prod hc').measurableSet), h' _ hV (hc.prod hc'), hP, restrict_smul]
  obtain ⟨ν,hν⟩ := marginal P (hc.prod hc') (hV.trans hd) hP (c • dg) dx.measure dy.measure
    addHaarMeasure_self addHaarMeasure_self hr'
  refine ⟨dx, ⟨b • dy.measure, hβ, inferInstance⟩, ν, ?_, hν⟩
  change Measure.map (fun z => s * q z) ((dx.measure.restrict U).prod ((b • dy.measure).restrict V)) = _
  rw [prod_restrict,prod_smul_right, ← hn]
  have hq' := (q.continuousOn.mono (hU.trans hs)).aemeasurable (μ := μ) (hc.prod hc').measurableSet
  change Measure.map ((s * ·) ∘ q) _ = _
  rw [← (measurable_const_mul s).aemeasurable.map_map_of_aemeasurable hq', h _ hU (hc.prod hc')]
  let S := (fun z => s * q z) '' (U ×ˢ V)
  have hmS : MeasurableSet S := ((hc.prod hc').image_of_continuousOn
    (continuousOn_const.mul (q.continuousOn.mono (hU.trans hs)))).measurableSet
  have hpre : (s * ·) ⁻¹' S = q '' (U ×ˢ V) := by
    change (s * ·) ⁻¹' (((s * ·) ∘ q) '' (U ×ˢ V)) = _
    rw [show ((s * ·) ∘ q) '' (U ×ˢ V) = (s * ·) '' (q '' (U ×ˢ V)) by rw [image_image]; rfl]
    exact preimage_image_eq _ (mul_right_injective s)
  rw [← hpre, ← Measure.restrict_map (measurable_const_mul s) hmS, map_mul_left_eq_self]

end Langlands.Endoscopy.Generic.Transverse
