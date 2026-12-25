import Mathlib.MeasureTheory.Measure.WithDensity
import Langlands.Endoscopy.Tempered.WeightedOrbitConvergenceStatement
import Langlands.Endoscopy.Tempered.OrbitConvergenceProof
import Langlands.Endoscopy.Tempered.ExponentialModulusProof

/-! # Restricting the image of weighted additive Haar measure to an orbit -/

noncomputable section
open scoped Topology ENNReal NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration HarmonicAnalysis

universe g y f v

private theorem orbit_borel {G X : Type*} [Group G] [TopologicalSpace G]
    [SigmaCompactSpace G] [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] (x : X) : MeasurableSet (orbit G x) := by
  have hc : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  obtain ⟨K,hK,h⟩ := isSigmaCompact_range hc
  change MeasurableSet (Set.range (fun g : G => g • x))
  rw [← h]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Construct the relatively invariant measure by restricting the image of
weighted Haar measure to the orbit. -/
theorem weightedOrbitConvergence : WeightedOrbitConvergenceStatement.{g,y,f,v} := by
  intro G _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ x P hP _ _ F _ _ _ _ V _ _ _ _ _ i hi w hw h hp
  borelize V
  let _ : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let _ := IsModuleTopology.isTopologicalAddGroup F V
  let _ := t2Space_of_finiteDimensional F V
  let _ := locallyCompactSpace_of_finiteDimensional F V
  let μ₀ : Measure V := addHaar
  let W : V → ℝ≥0∞ := fun u => w u
  have hmW : Measurable W := hw.measurable.coe_nnreal_ennreal
  let μ := μ₀.withDensity W
  have : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_coe hw
  let σ := (μ.map i).restrict (orbit G x)
  have ho : MeasurableSet (orbit G x) := orbit_borel x
  have hi' := hi.continuous.measurable
  have : IsFiniteMeasureOnCompacts σ := by
    constructor
    intro K hK
    refine lt_of_le_of_lt (Measure.restrict_le_self K) ?_
    rw [Measure.map_apply hi' hK.measurableSet]
    exact (hi.isCompact_preimage hK).measure_lt_top
  have hσ : σ ≠ 0 := by
    obtain ⟨v,hpos,hv⟩ := h
    suffices 0 < σ Set.univ by
      intro hz
      rw [hz, Measure.coe_zero, Pi.zero_apply] at this
      exact lt_irrefl _ this
    unfold σ
    rw [Measure.restrict_apply_univ, Measure.map_apply hi' ho]
    rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero hmW]
    refine (measure_pos_of_mem_nhds μ₀ (x := v) ?_).ne'
    refine Filter.inter_mem ?_ hv
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds hpos)] with u hu
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt hu)
  intro H _ _ _ _ _ dg _ _ dh _ _ ν hν
  refine orbitConvergence G x P hP σ hσ (ae_restrict_mem ho) ?_ dg dh ν hν
  intro p
  obtain ⟨T,hT,hdet⟩ := hp p
  let a (y : X) := p.val⁻¹ • y
  have ha : Measurable a := (continuous_const.smul continuous_id).measurable
  have hpre : a ⁻¹' orbit G x = orbit G x := by
    ext y
    constructor
    · intro hy
      have := mem_orbit_of_mem_orbit p.val (show a y ∈ orbit G x from hy)
      simpa [a] using this
    · exact fun hy => mem_orbit_of_mem_orbit p.val⁻¹ hy
  have hcomp : a ∘ i = i ∘ T.symm := by
    funext w
    change p.val⁻¹ • i w = i (T.symm w)
    rw [inv_smul_eq_iff, ← hT, T.apply_symm_apply]
  have hm : Measurable T.symm :=
    (IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap).measurable
  have hmT : Measurable T :=
    (IsModuleTopology.continuous_of_linearMap T.toLinearMap).measurable
  have hlin : μ.map T.symm = (modularCharacter p : ℝ≥0∞) • μ := by
    have hchange : μ.map T.symm = (μ₀.map T.symm).withDensity (W ∘ T) := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
        setLIntegral_map hs (hmW.comp hmT) hm]
      simp only [Function.comp_apply, T.apply_symm_apply]
    let d := distribHaarChar F (LinearEquiv.det T)
    have hscale : (d : ℝ≥0∞) • (W ∘ T) = (modularCharacter p : ℝ≥0∞) • W := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, W, ← ENNReal.coe_mul]
      exact congrArg ENNReal.ofNNReal (hdet z).symm
    rw [hchange, map_inverse_linear]
    change ((d : ℝ≥0∞) • μ₀).withDensity (W ∘ T) = _
    rw [withDensity_smul_measure, ← withDensity_smul _ (hmW.comp hmT), hscale,
      withDensity_smul _ hmW]
  have hmap : (μ.map i).map a = (modularCharacter p : ℝ≥0∞) • μ.map i := by
    rw [Measure.map_map ha hi', hcomp, ← Measure.map_map hi' hm, hlin,
      Measure.map_smul _ hi'.aemeasurable]
  have hres := Measure.restrict_map (μ := μ.map i) ha ho
  rw [hpre, hmap, Measure.restrict_smul] at hres
  exact hres.symm

end Langlands.Endoscopy.Tempered
