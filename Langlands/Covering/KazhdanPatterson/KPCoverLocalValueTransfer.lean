import Langlands.Covering.KazhdanPatterson.KPCoverDensityRecovery
import Langlands.HarmonicAnalysis.Distribution.Convolution

/-! # Local constant values from Fourier vanishing and test pushforwards -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange BaseChange.CompactCharacterBound JacquetLanglands HarmonicAnalysis UnitConjugation
  MeasureTheory Measure Function Set Metric _root_.Topology
open Hecke.TestFunction (characteristic characteristic_apply)

section Fourier

variable {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [ProperSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
  (μ : Measure X) [μ.IsAddHaarMeasure] {e : X → X → ℂ} (he : IsSelfDualBicharacter e)

/-- Beyond some radius all Fourier evaluations on translates of a compact
open additive subgroup vanish. -/
def HasBoundedCosetSpectrum (D : Distribution X) : Prop :=
  ∃ (L : AddSubgroup X) (hLo : IsOpen (L : Set X)) (hLc : IsCompact (L : Set X)),
    ∃ b > (0 : ℝ), ∀ x : X, b < ‖x‖ →
      D (bicharacterFourierSB μ he (latticeCosetTest L hLo hLc x)) = 0

/-- Boundedness on lattice cosets suffices for constancy near zero. -/
theorem hasLocalValue_zero_of_boundedCosetSpectrum (D : Distribution X)
    (hD : HasBoundedCosetSpectrum μ he D) : ∃ c : ℂ, HasLocalValue μ D 0 c := by
  classical
  obtain ⟨L, hLo, hLc, b, hb, hVan⟩ := hD
  obtain ⟨r, hr⟩ := hLc.isBounded.exists_norm_le
  have hR : 0 < max b r := hb.trans_le (le_max_left _ _)
  let M := (IsUltrametricDist.closedBall_openAddSubgroup X hR).toAddSubgroup
  have hMo : IsOpen (M : Set X) := IsUltrametricDist.isOpen_closedBall _ hR.ne'
  have hMc : IsCompact (M : Set X) := isCompact_closedBall _ _
  have hLM : L ≤ M := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr ((hr x hx).trans (le_max_right _ _))
  let Df := (bicharacterFourierSB μ he).dualMap D
  have hOut (x : X) (hx : x ∉ M) : Df (latticeCosetTest M hMo hMc x) = 0 := by
    apply latticeCosetTest_eq_zero_of_le hLM hLo hLc hMo hMc Df x
    intro l hl
    apply hVan
    by_contra! h
    have hx' : x + l ∈ M := mem_closedBall_zero_iff.mpr (h.trans (le_max_left _ _))
    exact hx (by simpa using M.sub_mem hx' hl)
  let c := Df (latticeCosetTest M hMo hMc 0)
  let E := c • Distribution.dirac (0 : X)
  have hKer : latticeInvariantTests M ≤ LinearMap.ker (Df - E) := by
    rw [← latticeCosetSpan M hMo hMc]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    change Df (latticeCosetTest M hMo hMc x) - c * latticeCosetTest M hMo hMc x 0 = 0
    rw [sub_eq_zero]
    by_cases hx : x ∈ M
    · have hq : QuotientAddGroup.mk' M x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
      have hEq : latticeCosetTest M hMo hMc x = latticeCosetTest M hMo hMc 0 := by
        apply Hecke.TestFunction.ext
        intro y
        simp only [latticeCosetTest_apply, hq, map_zero]
      rw [hEq, latticeCosetTest_apply, ite_eq_left rfl, mul_one]
    · have hq : QuotientAddGroup.mk' M 0 ≠ QuotientAddGroup.mk' M x := by
        rw [map_zero, ne_comm]
        exact fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
      rw [hOut x hx, latticeCosetTest_apply, ite_eq_right hq, mul_zero]
  let J := he.annihilator (M : Set X)
  have hJM : he.annihilator (J : Set X) = M := compactOpenDoubleAnnihilator he M μ hMo hMc
  obtain ⟨a, _, hEq⟩ := exists_fourierRestrictionDensity_reflect μ he J D E (θ := fun _ => c)
    (by
      intro g hg
      have hgM : g ∈ latticeInvariantTests M := by
        change ∀ t ∈ M, ∀ x, g (x + t) = g x
        simpa only [hJM] using hg
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hKer hgM))) (by
      intro g
      change c * (∫ x, e 0 x * g x ∂μ) = ∫ x, c * g x ∂μ
      simp only [he.map_zero_left, one_mul, integral_const_mul])
  refine ⟨(a : ℂ)⁻¹ * c, J, he.isOpen_annihilator hMc, J.zero_mem, fun f hf => ?_⟩
  rw [hEq f hf, integral_const_mul]

end Fourier

section Transfer

open TopologicalSpace
open scoped ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [borelX : BorelSpace X] [MeasurableSpace Y] [borelY : BorelSpace Y]
  {μ : Measure X} {ν : Measure Y}
  {p : X → Y} {P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y}

private def cutoffPullback [T2Space X] (hp : Continuous p) {K : Set X}
    (hK : IsClopen K) (hKc : IsCompact K) (g : SchwartzBruhat Y) : SchwartzBruhat X :=
  ⟨fun x => characteristic hK hKc x * g (p x),
    (characteristic hK hKc).locallyConstant.mul (g.locallyConstant.comp_continuous hp),
    (characteristic hK hKc).hasCompactSupport.mul_right⟩

/-- Constancy of a pulled-back distribution near a source point gives the
same constant at its image. -/
theorem hasLocalValue_of_testPushforward [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (hp : Continuous p) (hP : SchwartzBruhat.IsTestPushforward μ ν p P)
    {D : Distribution Y} {x : X} {c : ℂ} (h : HasLocalValue μ (D.comp P) x c) :
    HasLocalValue ν D (p x) c := by
  obtain ⟨U, hU, hx, hD⟩ := h
  obtain ⟨K, hKc, hK, hxK, hKU⟩ := exists_compact_clopen (hU.mem_nhds hx)
  let φ := characteristic hK hKc
  obtain ⟨r, hr, hm⟩ := hP.exists_compactClopenDensity hp hK hKc
  let a := P φ (p x)
  let V : Set Y := {y | P φ y = a}
  have hV : IsOpen V := (P φ).locallyConstant.isOpen_fiber a
  have ha : a ≠ 0 := by
    intro ha
    have hv0 : (μ.restrict K).map p V = 0 := by
      rw [hm, withDensity_apply _ hV.measurableSet]
      apply setLIntegral_eq_zero hV.measurableSet
      intro y hy
      have h := (hr y).symm.trans (hy.trans ha)
      simpa using h
    rw [Measure.map_apply hp.measurable hV.measurableSet,
      Measure.restrict_apply (hp.measurable hV.measurableSet)] at hv0
    exact (hV.preimage hp).inter hK.2 |>.measure_pos μ ⟨x, rfl, hxK⟩ |>.ne' hv0
  refine ⟨V, hV, rfl, fun g hg => ?_⟩
  let f := cutoffPullback hp hK hKc g
  have hf : support (f : X → ℂ) ⊆ U := by
    intro z hz
    apply hKU
    by_contra h
    exact hz (by simp [f, cutoffPullback, characteristic_apply, h])
  have hfg : P f = a • g := by
    apply Hecke.TestFunction.ext
    intro y
    have hprod : P f = ⟨fun y => P φ y * g y, (P φ).locallyConstant.mul g.locallyConstant,
        (P φ).hasCompactSupport.mul_right⟩ := by
      let q : LocallyConstant Y ℂ := ⟨fun y => P φ y * g y,
        (P φ).locallyConstant.mul g.locallyConstant⟩
      suffices hq : Distribution.density ν ⟨P f, (P f).locallyConstant⟩ =
          Distribution.density ν q from
        Hecke.TestFunction.ext fun t => congrArg (fun m : LocallyConstant Y ℂ => m t)
          (Distribution.RenardHaar.density_injective ν hq)
      ext k
      change (∫ y, P f y * k y ∂ν) = ∫ y, (P φ y * g y) * k y ∂ν
      let t : SchwartzBruhat Y := ⟨fun y => g y * k y, g.locallyConstant.mul k.locallyConstant,
        g.hasCompactSupport.mul_right⟩
      rw [hP f k, show (∫ y, (P φ y * g y) * k y ∂ν) = ∫ y, P φ y * t y ∂ν by
        congr 1
        funext y
        exact mul_assoc _ _ _]
      rw [hP φ t]
      congr 1
      funext z
      exact mul_assoc _ _ _
    rw [hprod]
    change P φ y * g y = a * g y
    by_cases hy : g y = 0
    · simp [hy]
    · rw [show P φ y = a from hg hy]
  have hid := hD f hf
  have hint : (∫ z, f z ∂μ) = a * ∫ y, g y ∂ν := by
    change (∫ z, φ z * g (p z) ∂μ) = _
    rw [← hP φ g, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : g y = 0
    · simp [hy]
    · rw [show P φ y = a from hg hy]
  rw [LinearMap.comp_apply, hfg, map_smul, smul_eq_mul, hint, mul_left_comm c] at hid
  exact mul_left_cancel₀ ha hid

end Transfer

/-- A local constant value in the second coordinate is also a local value of
the product with the measure in the first coordinate. -/
theorem hasLocalValue_tensor_ofMeasure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {ξ : Measure Y} [IsFiniteMeasureOnCompacts ξ] {T : Distribution Y}
    (x : X) {y : Y} {c : ℂ} (h : HasLocalValue ξ T y c) :
    HasLocalValue (μ.prod ξ) (Distribution.tensor (Distribution.ofMeasure μ) T) (x, y) c := by
  obtain ⟨V, hV, hyV, hT⟩ := h
  refine ⟨univ ×ˢ V, isOpen_univ.prod hV, ⟨trivial, hyV⟩, fun f hf => ?_⟩
  have hI : Integrable f (μ.prod ξ) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  rw [Distribution.tensor_apply, Distribution.ofMeasure_apply, integral_prod _ hI,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [Distribution.partialApplySnd_apply, hT]
  · rfl
  · exact fun b hb => (hf (show (a, b) ∈ support (f : X × Y → ℂ) from hb)).2

end Langlands.KazhdanPatterson
