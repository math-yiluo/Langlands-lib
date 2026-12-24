import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedAverage
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBoundaryMean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.NormOneIdeleClass
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F]
local notation "A" => Adeles F
local notation "d" => Global.diagonal F
local notation "v" => IdeleAbsoluteValue.full F
local notation "P" => principalAdeles F

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
local notation "I" => normOneIdeles F
local notation "Γ" => normOnePrincipal F
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩

variable {X : Type} [TopologicalSpace X] (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
    {β : X → ℝ} {f : Adeles F × X → ℂ}
variable (χ : Ideles F →* ℂ)
    (hχ : Continuous χ) (hn : ∀ t, ‖χ t‖ = 1) (hp : ∀ a, χ (diagonalUnits F a) = 1)
    (hχ₁ : ∃ u : (↥(normOneIdeles F)), χ u.val ≠ 1)

open private eventually_boundary_norm from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBoundaryMean
open private curry_support from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBoundaryMean

/-- Character-weighted norm-one average at a shifted truncation boundary. -/
def jordanTwistedBoundary (β : X → ℝ) (f : A × X → ℂ) (r : ℝ) (k : X) : ℂ :=
  jordanTwistedAverage F ν χ (fun y => f (y,k)) (splitIdele F (β k - 2 * r))

variable [CompactSpace X] (μ : Measure (Adeles F)) [IsAddHaarMeasure μ]
include hχ hn hp hχ₁

/-- Compact parameter shifts preserve the cancellation from a nontrivial character. -/
theorem tendstoUniformly_jordanTwistedBoundary {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    (hβ : Continuous β) (hf : Continuous f) (hc : HasCompactSupport f) :
    TendstoUniformly (jordanTwistedBoundary F ν χ β f) (fun _ => 0) atTop := by
  let g : C(A × X,ℂ) := ⟨f,hf⟩
  have hg := curry_support F g hc
  have h := tendsto_jordanTwistedAverage F ν χ hχ hn hp hχ₁ hB hν μ hD hμ g.curry.continuous hg
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨V,hV,hsub⟩ := Metric.tendsto_nhds.mp h ε hε
  filter_upwards [eventually_boundary_norm F hβ hV] with r hr k
  let t := splitIdele F (β k - 2*r)
  have hd : dist (jordanTwistedAverage F ν χ g.curry t) 0 < ε :=
    hsub (show t ∈ (fun t => (v t : ℝ≥0)) ⁻¹' V from hr k)
  rw [dist_zero_right] at hd
  have he := ((jordanTwistedAverage F ν χ g.curry t).norm_coe_le_norm k).trans_lt hd
  rw [jordanTwistedAverage,ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_jordanTwistedValue F ν χ hχ hn g.curry.continuous hg t)] at he
  rw [dist_zero_left]
  exact he

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The twisted boundary integrates to a quantity tending to zero. -/
theorem tendsto_integral_jordanTwistedBoundary [SFinite ν] (κ : Measure X) [IsFiniteMeasure κ]
    {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν) (hν : ν B = 1)
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    (hβ : Continuous β) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun r => ∫ k, jordanTwistedBoundary F ν χ β f r k ∂κ) atTop (𝓝 0) := by
  have h := tendstoUniformly_jordanTwistedBoundary F ν χ hχ hn hp hχ₁ μ hB hν hD hμ hβ hf hc
  rw [← integral_zero X ℂ (μ := κ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) (Eventually.of_forall h.tendsto_at)
  · refine Eventually.of_forall fun r => ?_
    let t := fun k => splitIdele F (β k - 2*r)
    have ht : Continuous t := (continuous_splitIdele F).comp (hβ.sub continuous_const)
    have hu : Continuous (fun p : X × (↥I) => f ((t p.1).val * jordanNormOneValue F p.2,p.1)) :=
      hf.comp ((((Units.continuous_val.comp ht).comp continuous_fst).mul
        ((continuous_jordanNormOneValue F).comp continuous_snd)).prodMk continuous_fst)
    have hu' : Continuous (fun p : X × (↥I) => χ p.2.val * f ((t p.1).val * jordanNormOneValue F p.2,p.1)) :=
      (hχ.comp (continuous_subtype_val.comp continuous_snd)).mul hu
    have hw : Continuous (fun k => ((v (t k) : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp ((v).continuous.comp ht))
    exact (hw.stronglyMeasurable.smul (hu'.stronglyMeasurable.integral_prod_right' (ν := ν))).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp h 1 one_pos] with r hr
    refine Eventually.of_forall fun k => ?_
    have hd : dist 0 (jordanTwistedBoundary F ν χ β f r k) < 1 := hr k
    rw [dist_zero_left] at hd
    exact hd.le

end Langlands.KazhdanPatterson.RankTwoMoments
