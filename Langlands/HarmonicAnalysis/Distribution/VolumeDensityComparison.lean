import Langlands.HarmonicAnalysis.Distribution.PushforwardLocalDensity
import Langlands.HarmonicAnalysis.Distribution.LocalValuesDensity

/-! # Almost-everywhere density comparison under a volume pushforward -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open Function MeasureTheory Set TopologicalSpace
open Hecke.TestFunction (characteristic characteristic_apply)
open scoped NNReal ENNReal _root_.Topology

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
  (p : X → Y) (P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y)

/-- If a density pulls back through the test pushforward to a locally integrable
density, the latter agrees almost everywhere with the ordinary composition. -/
def VolumeDensityComparisonStatement
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (p : X → Y) (P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y) (θ : Y → ℂ) (σ : X → ℂ) : Prop :=
  Continuous p → SchwartzBruhat.IsTestPushforward μ ν p P →
  LocallyIntegrable θ ν → LocallyIntegrable σ μ →
  (∀ a : SchwartzBruhat X,
    (∫ y, θ y * P a y ∂ν) = ∫ x, σ x * a x ∂μ) →
  θ ∘ p =ᵐ[μ] σ

theorem volumeDensityComparison (θ : Y → ℂ) (σ : X → ℂ) :
    VolumeDensityComparisonStatement μ ν p P θ σ := by
  intro hp hP hθ hσ hEq
  have hClopen (C : Set X) (hCc : IsCompact C) (hC : IsClopen C) :
      IntegrableOn (θ ∘ p) C μ ∧ (∫ x in C, θ (p x) ∂μ) = ∫ x in C, σ x ∂μ := by
    let a := characteristic hC hCc
    obtain ⟨r, hr, hmap⟩ := hP.exists_compactClopenDensity hp hC hCc
    let τ := ν.withDensity (fun y => (r y : ℝ≥0∞))
    have hθP : Integrable (fun y => P a y * θ y) ν := by
      simpa only [smul_eq_mul] using hθ.integrable_smul_left_of_hasCompactSupport
        (P a).continuous (P a).hasCompactSupport
    have hIntegrand (y : Y) : r y • θ y = P a y * θ y := by
      rw [NNReal.smul_def, Complex.real_smul, hr y]
    have hθτ : Integrable θ τ := by
      apply (integrable_withDensity_iff_integrable_smul r.continuous.measurable).2
      simpa only [hIntegrand] using hθP
    have hθmap : Integrable θ ((μ.restrict C).map p) := hmap.symm ▸ hθτ
    refine ⟨hθmap.comp_measurable hp.measurable, ?_⟩
    calc
      _ = ∫ y, θ y ∂τ := by
        rw [show τ = (μ.restrict C).map p from hmap.symm,
          integral_map hp.measurable.aemeasurable hθmap.aestronglyMeasurable]
      _ = ∫ y, θ y * P a y ∂ν := by
        rw [integral_withDensity_eq_integral_smul r.continuous.measurable]
        simp only [hIntegrand, mul_comm]
      _ = ∫ x, σ x * a x ∂μ := hEq a
      _ = _ := by
        rw [← integral_indicator hC.isOpen.measurableSet]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ C <;> simp [a, characteristic_apply, hx]
  have hLocal (K : Set X) (hKc : IsCompact K) (hK : IsClopen K) :
      θ ∘ p =ᵐ[μ.restrict K] σ := by
    obtain ⟨hi, he⟩ := hClopen K hKc hK
    apply Distribution.ae_eq_of_setIntegral_compactClopen hi
      (hσ.integrableOn_isCompact hKc) he
    intro C hCc hC
    rw [Measure.restrict_restrict hC.isOpen.measurableSet]
    exact (hClopen (C ∩ K) (hCc.inter_right hK.isClosed) (hC.inter hK)).2
  choose K hKc hK hxK _ using fun x : X => exists_compact_clopen (Filter.univ_mem : univ ∈ 𝓝 x)
  have hCover : ⋃ x, K x = univ := iUnion_eq_univ_iff.2 fun x => ⟨x, hxK x⟩
  obtain ⟨S, hS, hEqS⟩ := isOpen_iUnion_countable K (fun x => (hK x).isOpen)
  have hRest : μ.restrict univ = μ := Measure.restrict_univ
  rw [← hRest, ← hCover, ← hEqS]
  exact (ae_eq_restrict_biUnion_iff K hS (θ ∘ p) σ).2 (fun x _ => hLocal _ (hKc x) (hK x))

omit [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] in
/-- For a volume pushforward, an almost-everywhere condition on the image of
a compact clopen neighborhood holds almost everywhere near the image point. -/
theorem exists_open_ae_of_testPushforward [μ.IsOpenPosMeasure]
    (hp : Continuous p) (hP : SchwartzBruhat.IsTestPushforward μ ν p P)
    {K : Set X} (hKc : IsCompact K) (hK : IsClopen K) {x : X} (hx : x ∈ K)
    {b : Y → Prop} (hb : MeasurableSet {y | b y})
    (hae : ∀ᵐ z ∂μ.restrict K, b (p z)) :
    ∃ V : Set Y, IsOpen V ∧ p x ∈ V ∧ ∀ᵐ y ∂ν.restrict V, b y := by
  obtain ⟨r, _, hmap⟩ := hP.exists_compactClopenDensity hp hK hKc
  let V := {y : Y | r y = r (p x)}
  have hV : IsOpen V := r.isLocallyConstant.isOpen_fiber _
  have hpos : r (p x) ≠ 0 := by
    intro hzero
    have hVzero : (μ.restrict K).map p V = 0 := by
      rw [hmap, withDensity_apply _ hV.measurableSet]
      apply setLIntegral_eq_zero hV.measurableSet
      intro y hy
      change r y = r (p x) at hy
      change (r y : ℝ≥0∞) = 0
      rw [hy, hzero, ENNReal.coe_zero]
    rw [Measure.map_apply hp.measurable hV.measurableSet,
      Measure.restrict_apply (hV.measurableSet.preimage hp.measurable)] at hVzero
    exact ((hV.preimage hp).inter hK.isOpen).measure_ne_zero μ ⟨x, rfl, hx⟩ hVzero
  have hMap : ∀ᵐ y ∂(μ.restrict K).map p, b y := (ae_map_iff hp.measurable.aemeasurable hb).2 hae
  rw [hmap, ae_withDensity_iff r.continuous.measurable.coe_nnreal_ennreal] at hMap
  refine ⟨V, hV, rfl, ?_⟩
  filter_upwards [ae_restrict_mem hV.measurableSet, ae_restrict_of_ae hMap] with y hy hb'
  change r y = r (p x) at hy
  exact hb' (by rw [hy]; exact ENNReal.coe_ne_zero.mpr hpos)

end Langlands.HarmonicAnalysis
