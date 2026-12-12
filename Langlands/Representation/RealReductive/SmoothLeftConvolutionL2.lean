import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Langlands.Representation.RealReductive.SmoothTestPullbackL2

/-! # Smooth representatives of convolution with an `L²` function -/

noncomputable section

open Filter Function Langlands.Geometry.Manifold Langlands.LinearLieGroup
  MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Left convolution of an `L²` class with a smooth compactly supported kernel,
written with the kernel evaluated at `g y⁻¹`. -/
def smoothLeftConvolutionL2 (κ : R.smoothTestFunctions) (v : Lp ℂ 2 μ) (g : G) : ℂ :=
  ∫ y, (κ : G → ℂ) (g * y⁻¹) * v y ∂μ

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] in
private theorem integrable_indicator_norm_L2 {K : Set G} (hK : IsCompact K)
    (hKm : MeasurableSet K) (v : Lp ℂ 2 μ) :
    Integrable (K.indicator fun y => ‖v y‖) μ := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact (integrable_indicator_iff hKm).2 (((Lp.memLp v).restrict K).norm.integrable (by norm_num))

theorem contMDiff_smoothLeftConvolutionL2 (κ : R.smoothTestFunctions) (v : Lp ℂ 2 μ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (R.smoothLeftConvolutionL2 μ κ v) := by
  let := R.t2Space
  let := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let f (φ : R.smoothTestFunctions) (y x : G) : ℂ := v y • (φ : G → ℂ) (y * x)
  let step (X : GroupLieAlgebra I G) (φ : R.smoothTestFunctions) : R.smoothTestFunctions :=
    ⟨groupDirectionalValue I X (φ : G → ℂ), contMDiff_groupDirectionalValue I X φ.2.1,
      φ.2.2.groupDirectionalValue X⟩
  have hs (φ : R.smoothTestFunctions) (y : G) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (f φ y) := by
    exact ((ContinuousLinearMap.mul ℝ ℂ (v y)).contDiff.contMDiff).comp
      (φ.2.1.comp (contMDiff_mul_left (a := y)))
  have hd (φ : R.smoothTestFunctions) (y : G) (X : GroupLieAlgebra I G) :
      groupDirectionalValue I X (f φ y) = f (step X φ) y := by
    funext x
    change groupDirectionalValue I X (v y • fun x => (φ : G → ℂ) (y * x)) x =
      v y • groupDirectionalValue I X (φ : G → ℂ) (y * x)
    have hφ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (φ : G → ℂ) (y * x)) :=
      φ.2.1.comp (contMDiff_mul_left (a := y))
    rw [groupDirectionalValue_const_smul I X (v y) hφ, groupDirectionalValue_leftTranslation]
  have hm (φ : R.smoothTestFunctions) (g : G) : AEStronglyMeasurable (fun y => f φ y g) μ :=
    (Lp.aestronglyMeasurable v).smul (φ.2.1.continuous.comp
      (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hdom (φ : R.smoothTestFunctions) (g : G) :
      ∃ U ∈ 𝓝 g, ∃ bound : G → ℝ, Integrable bound μ ∧ ∀ y, ∀ x ∈ U, ‖f φ y x‖ ≤ bound y := by
    obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds g
    let K := tsupport (φ : G → ℂ) * U⁻¹
    have hK : IsCompact K := φ.2.2.isCompact.mul hUc.inv
    obtain ⟨C, hC⟩ := φ.2.2.exists_bound_of_continuous φ.2.1.continuous
    refine ⟨U, hU, fun y => C * K.indicator (fun z => ‖v z‖) y,
      (integrable_indicator_norm_L2 μ hK hK.measurableSet v).const_mul C, ?_⟩
    intro y x hx
    change ‖v y • (φ : G → ℂ) (y * x)‖ ≤ C * K.indicator (fun z => ‖v z‖) y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      rw [norm_smul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC (y * x)) (norm_nonneg _)
    · have hzero : (φ : G → ℂ) (y * x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hy (mem_mul.mpr ⟨y * x, h, x⁻¹, by simpa using hx, by simp⟩)
      simp [hzero, indicator_of_notMem hy]
  have hinv : ContMDiff I I ∞ (fun x : G => x⁻¹) := contMDiff_inv I ∞
  let κInv := R.smoothTestPullback (Homeomorph.inv G) hinv hinv κ
  have h := (contMDiff_integral_of_dominated_invariantDerivatives (μ := μ) (f := f)
    step hs hd hm hdom).1 κInv
  convert h.comp hinv using 1
  funext x
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (κ : G → ℂ) (x * y⁻¹) * v y = v y * (κ : G → ℂ) ((y * x⁻¹)⁻¹)
    rw [mul_inv_rev, inv_inv, mul_comm]

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem tsupport_smoothLeftConvolutionL2_subset (κ : R.smoothTestFunctions) (v : Lp ℂ 2 μ)
    {K : Set G} (hK : IsCompact K) (hv : ∀ᵐ y ∂μ, y ∉ K → v y = 0) :
    tsupport (R.smoothLeftConvolutionL2 μ κ v) ⊆ tsupport (κ : G → ℂ) * K := by
  let := R.t2Space
  apply closure_minimal _ (κ.2.2.isCompact.mul hK).isClosed
  intro g hg
  by_contra hnot
  apply hg
  unfold smoothLeftConvolutionL2
  refine (integral_congr_ae ?_).trans (integral_zero G ℂ)
  filter_upwards [hv] with y hy
  by_cases hyK : y ∈ K
  · have hk : (κ : G → ℂ) (g * y⁻¹) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      exact hnot (mem_mul.mpr ⟨g * y⁻¹, hz, y, hyK, by simp⟩)
    simp [hk]
  · simp [hy hyK]

end Langlands.RealReductive.RealReductiveGroup
