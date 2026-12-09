import Langlands.Representation.Archimedean.CoverOppositeWeightDecay
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Measure on the opposite logarithmic chart

Pull back the compact quotient measure along the open chart for a lifted
minimal parabolic. Powers of the opposite weight give integrable polynomial
envelopes for this measure.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "Q" => P.CoverCompactQuotient p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "chart" => P.coverOppositeCompactCoordinate p hp hP
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP

variable [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure (R.coverMaximalCompact p))

/-- The pullback of compact quotient measure to the opposite logarithmic coordinates. -/
def coverOppositeChartMeasure : Measure W :=
  (μ.map (QuotientGroup.mk : K → Q)).comap chart

local notation "ν" => P.coverOppositeChartMeasure p hp hP μ

theorem coverOppositeChartMeasure_apply {S : Set W} (hS : MeasurableSet S) :
    ν S = μ ((QuotientGroup.mk : K → Q) ⁻¹' (chart '' S)) := by
  have hchart := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).measurableEmbedding
  rw [coverOppositeChartMeasure, hchart.comap_apply,
    Measure.map_apply QuotientGroup.continuous_mk.measurable (hchart.measurableSet_image' hS)]

omit [BorelSpace (R.coverMaximalCompact p)] in
/-- The pushforward through the chart recovers the compact quotient measure on its image. -/
theorem map_coverOppositeChartMeasure :
    Measure.map chart ν = (μ.map (QuotientGroup.mk : K → Q)).restrict (range chart) :=
  (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).measurableEmbedding.map_comap _

instance instIsFiniteMeasureCoverOppositeChartMeasure [IsFiniteMeasure μ] :
    IsFiniteMeasure ν :=
  ⟨by
    rw [P.coverOppositeChartMeasure_apply p hp hP μ MeasurableSet.univ]
    exact measure_lt_top μ _⟩

instance instIsOpenPosMeasureCoverOppositeChartMeasure [Measure.IsOpenPosMeasure μ] :
    Measure.IsOpenPosMeasure ν := by
  constructor
  intro S hS hne
  have hopen := (P.isOpenEmbedding_coverOppositeCompactCoordinate p hp hP).isOpenMap _ hS
  rw [P.coverOppositeChartMeasure_apply p hp hP μ hS.measurableSet]
  refine (hopen.preimage QuotientGroup.continuous_mk).measure_ne_zero μ ?_
  obtain ⟨Y, hY⟩ := hne
  exact ⟨P.coverCompactCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra)), Y, hY, rfl⟩

theorem integrable_coverOppositeCoordinateWeight_pow [IsFiniteMeasure μ] (N : ℕ) :
    Integrable (fun Y : W => ω Y ^ N) ν := by
  refine (integrable_const (1 : ℝ)).mono'
    ((P.continuous_coverOppositeCoordinateWeight p hp hP).pow N).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun Y => by
    obtain ⟨h₀, h₁⟩ := P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h₀ N)]
    exact pow_le_one₀ h₀ h₁

/-- On the opposite chart every polynomial in the logarithmic norm has an integrable
envelope after multiplication by a suitable power of the weight. -/
theorem exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow [IsFiniteMeasure μ] (m : ℕ) :
    ∃ N : ℕ, Integrable (fun Y : W => (1 + ‖Y‖) ^ m * ω Y ^ N) ν := by
  obtain ⟨N, B, _, hB⟩ := P.exists_pow_mul_coverOppositeCoordinateWeight_pow_le p hp hP m
  refine ⟨N, (integrable_const B).mono' ?_ (Filter.Eventually.of_forall fun Y => ?_)⟩
  · exact (((continuous_const.add continuous_norm).pow m).mul
      ((P.continuous_coverOppositeCoordinateWeight p hp hP).pow N)).aestronglyMeasurable
  · have h₀ := (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact hB Y
    · positivity

end Langlands.RealReductive.ParabolicPair
