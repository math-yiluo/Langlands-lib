import Langlands.Global.FiberTranslationBound
import Langlands.Global.CompactOpenFiber
import Langlands.Global.FiberTransport

/-! # Nonvanishing of continuous fibers by a compact open lower bound -/
noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure TopologicalSpace Set Filter Topology
open scoped Pointwise ENNReal NNReal

namespace Langlands.Global.WeilSiegel

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z]

/-- A compact open test whose pushforward dominates a positive multiple
of the reference measure locally around each target point. -/
def HasPositiveBoxBound (q : X → Z) (η : Measure X) (ρ : Measure Z) : Prop :=
  ∀ w : Z, ∃ (S : Set X) (J : Set Z) (c : ℝ), IsCompact S ∧ IsOpen S ∧ J ∈ 𝓝 w ∧ 0 < c ∧
    ∀ T ⊆ J, IsCompact T → IsOpen T → ρ.real T * c ≤ η.real (S ∩ q ⁻¹' T)

section
variable [T2Space X] [BorelSpace X] [T2Space Z] [BorelSpace Z]
    [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    {q : X → Z} {η : Measure X} {ρ : Measure Z} [IsFiniteMeasureOnCompacts ρ]
    [ρ.IsOpenPosMeasure] {ν : Z → Measure X}

omit [MeasurableSpace Z] [BorelSpace Z] in
private theorem small_test {w : Z} {U : Set Z} (hu : U ∈ 𝓝 w) :
    ∃ T : Set Z, w ∈ T ∧ T ⊆ U ∧ IsCompact T ∧ IsOpen T := by
  obtain ⟨K,hk,h⟩ := exists_compact_mem_nhds w
  obtain ⟨T,ht,hw,hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp (inter_mem hu h)
  exact ⟨T,hw,hs.trans inter_subset_left,hk.of_isClosed_subset ht.1 (hs.trans inter_subset_right),ht.2⟩

/-- A continuous disintegration with the local lower bound has no zero fiber. -/
theorem HasPositiveBoxBound.ne_zero (h : HasPositiveBoxBound q η ρ)
    (hq : Continuous q) (hd : HasContinuousFiberDensity q η ρ ν) (w : Z) : ν w ≠ 0 := by
  intro hn
  obtain ⟨S,J,c,hs,ho,hj,hc,hl⟩ := h w
  let f := openFiberTest S hs ho
  let D := hd.realDensity hq f
  have hw : D w = 0 := by
    change (∫ x, f x ∂ν w) = 0
    rw [hn,integral_zero_measure]
  have he : {z | D z < c/2} ∈ 𝓝 w := D.continuous.continuousAt.eventually
    (gt_mem_nhds (hw.trans_lt (half_pos hc)))
  obtain ⟨T,hwt,ht,hT,hTo⟩ := small_test (inter_mem hj he)
  have ht' : 0 < ρ.real T := ENNReal.toReal_pos (hTo.measure_ne_zero ρ ⟨w,hwt⟩)
    hT.measure_lt_top.ne
  have hD : η.real (S ∩ q ⁻¹' T) = ∫ z in T, D z ∂ρ := by
    have H := hd.isRealTestDensity hq f (openFiberTest T hT hTo) (openFiberTest T hT hTo).continuous
    have hx : (fun x => f x * openFiberTest T hT hTo (q x)) =
        (S ∩ q ⁻¹' T).indicator (fun _ => (1 : ℝ)) := by
      ext x
      by_cases h : x ∈ S <;> by_cases k : q x ∈ T <;> simp [f,openFiberTest_apply,h,k,indicator]
    have hz : (fun z => D z * openFiberTest T hT hTo z) = T.indicator D := by
      ext z
      simp [openFiberTest_apply,indicator]
    rw [hx,integral_indicator_const (1 : ℝ) (hs.measurableSet.inter (hT.measurableSet.preimage hq.measurable)),
      smul_eq_mul, mul_one, hz, integral_indicator hT.measurableSet] at H
    exact H
  have H := hl T (ht.trans inter_subset_left) hT hTo
  rw [hD] at H
  have H' := H.trans (setIntegral_mono_on (D.continuous.integrable_of_hasCompactSupport D.hasCompactSupport).integrableOn
    (integrableOn_const hT.measure_lt_top.ne) hT.measurableSet
    (show ∀ z ∈ T, D z ≤ c/2 from fun z hz => le_of_lt (ht hz).2))
  rw [setIntegral_const,smul_eq_mul] at H'
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (half_lt_self hc) ht')) H'

end

section
variable [T2Space X] [BorelSpace X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y] [BorelSpace Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]
    [T2Space Z] [BorelSpace Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    [SecondCountableTopology Z] [AddCommGroup Y] [IsTopologicalAddGroup Y]
    [AddCommGroup Z] [IsTopologicalAddGroup Z]

/-- Almost everywhere continuous lifts of translations in the last variable
suffice for a uniform positive lower bound near each output. -/
theorem hasPositiveBoxBound_of_translations [Nonempty X]
    (η : Measure X) [η.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts η]
    (μ : Measure Y) [μ.IsAddHaarMeasure] (ρ : Measure Z) [ρ.IsAddHaarMeasure]
    (q : X × Y → Z) (hq : Continuous q)
    (h : ∀ᵐ x ∂η, ∃ S : Z → Y, Continuous S ∧ ∀ w z, q (x,S w+z) = q (x,z)+w) :
    HasPositiveBoxBound q (η.prod μ) ρ := by
  intro w
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨K,hK,ho,hx⟩ := exists_compact_open_superset (isCompact_singleton (x := x))
  obtain ⟨V,hV,hv,h0⟩ := exists_compact_open_superset (isCompact_singleton (x := (0 : Y)))
  obtain ⟨J,hJ,hj,hw⟩ := exists_compact_open_superset (isCompact_singleton (x := w))
  let W := (fun p : Z × (X × Y) => p.1 - q p.2) '' (J ×ˢ (K ×ˢ V))
  have hW : IsCompact W := (hJ.prod (hK.prod hV)).image (by fun_prop)
  have hk := ho.measure_pos η ⟨x,hx rfl⟩
  obtain ⟨C,hC,hg⟩ := exists_positive_translationLocus η q h hk.ne' hW
  let G := K ∩ translationLocus q W C
  have hG : IsCompact G := hK.inter_right (isClosed_translationLocus hq W hC)
  obtain ⟨U,hU,hu,hsub⟩ := exists_compact_open_superset (hC.add hV)
  have hpos : 0 < ρ.real W + 1 := by positivity
  refine ⟨K ×ˢ U,J,μ.real V * η.real G / (ρ.real W + 1),hK.prod hU,ho.prod hu,
    hj.mem_nhds (hw rfl),div_pos (mul_pos (ENNReal.toReal_pos (hv.measure_pos μ
      ⟨0,h0 rfl⟩).ne' hV.measure_lt_top.ne) (ENNReal.toReal_pos hg hG.measure_lt_top.ne)) hpos,?_⟩
  intro T ht hT _
  have ha := translationLocus_bound μ ρ η q hq.measurable hK.measurableSet hG.measurableSet
    hV.measurableSet hU.measurableSet hT.measurableSet hW.measurableSet
    (fun a ha z hz u htu => ⟨(u,a,z),⟨ht htu,ha,hz⟩,rfl⟩)
    hsub (Subset.rfl : G ⊆ K ∩ translationLocus q W C)
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (measure_mono inter_subset_left |>.trans_lt (hK.prod hU).measure_lt_top).ne hW.measure_lt_top.ne) ha
  simp only [ENNReal.toReal_mul, ← measureReal_def] at hb
  rw [← mul_div_assoc,div_le_iff₀ hpos,← mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) measureReal_nonneg)

end

variable {q : X → Z} {η : Measure X} {ρ : Measure Z}

theorem HasPositiveBoxBound.smul (h : HasPositiveBoxBound q η ρ)
    {r : ℝ≥0} (hr : 0 < r) : HasPositiveBoxBound q (r • η) ρ := by
  intro w
  obtain ⟨S,J,c,hs,ho,hj,hc,hl⟩ := h w
  have hr' : 0 < (r : ℝ) := hr
  refine ⟨S,J,r*c,hs,ho,hj,mul_pos hr' hc,fun T ht hT hTo => ?_⟩
  rw [measureReal_nnreal_smul_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hl T ht hT hTo) hr'.le

theorem HasPositiveBoxBound.map [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [BorelSpace X] [BorelSpace Z] (e : X ≃ₜ Y) {p : Y → Z} (hp : Continuous p)
    (h : HasPositiveBoxBound (p ∘ e) η ρ) : HasPositiveBoxBound p (η.map e) ρ := by
  intro w
  obtain ⟨S,J,c,hs,ho,hj,hc,hl⟩ := h w
  have hS := e.isOpenMap S ho
  refine ⟨e '' S,J,c,hs.image e.continuous,hS,hj,hc,fun T ht hT hTo => ?_⟩
  rw [map_measureReal_apply e.continuous.measurable (hS.inter (hTo.preimage hp)).measurableSet,
    preimage_inter, preimage_image_eq _ e.injective]
  exact hl T ht hT hTo

end Langlands.Global.WeilSiegel
