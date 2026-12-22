import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanNormOneAverage
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitHeightLine
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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

/-- The norm-one average on the boundary of a shifted logarithmic truncation. -/
def jordanBoundaryMean (β : X → ℝ) (f : A × X → ℂ) (r : ℝ) (k : X) : ℂ :=
  jordanNormOneAverage F ν (fun y => f (y,k)) (splitIdele F (β k - 2 * r))

variable [CompactSpace X] (μ : Measure (Adeles F)) [IsAddHaarMeasure μ]

private theorem eventually_boundary_norm (hβ : Continuous β) {V : Set ℝ≥0} (hV : V ∈ 𝓝 0) :
    ∀ᶠ r : ℝ in atTop, ∀ k, (v (splitIdele F (β k - 2 * r)) : ℝ≥0) ∈ V := by
  obtain ⟨b,hb⟩ := (isCompact_range hβ).bddAbove
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [eventually_gt_atTop ((b - Real.log ε) / 2)] with r hr k
  apply hsub
  rw [Metric.mem_ball,splitIdele,IdeleAbsoluteValue.full_normSection]
  change dist (((PositiveRealTorus.expUnit (β k - 2*r) : ℝ≥0) : ℝ)) ((0 : ℝ≥0) : ℝ) < ε
  rw [NNReal.coe_zero,PositiveRealTorus.coe_expUnit,Real.dist_eq,sub_zero,
    abs_of_pos (Real.exp_pos _),← Real.lt_log_iff_exp_lt hε]
  linarith [hb (Set.mem_range_self (f := β) k)]

omit [CompactSpace X] in
private theorem curry_support (g : C(A × X,ℂ)) (hc : HasCompactSupport g) :
    HasCompactSupport g.curry := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro x hx
  by_contra h
  apply hx
  ext k
  exact by
    change g (x,k) = 0
    by_contra hne
    exact h ⟨(x,k),subset_tsupport g hne,rfl⟩

private theorem continuous_additive_mean (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun k => ∫ y, f (y,k) ∂μ) := by
  let g : C(A × X,ℂ) := ⟨f,hf⟩
  have hi := g.curry.continuous.integrable_of_hasCompactSupport (μ := μ) (curry_support F g hc)
  exact (show (fun k => (∫ y, g.curry y ∂μ) k) = (fun k => ∫ y, f (y,k) ∂μ) from
    funext (ContinuousMap.integral_apply hi)) ▸ (∫ y, g.curry y ∂μ).continuous

/-- The boundary limit is uniform in the compact parameter, even with a height shift. -/
theorem tendstoUniformly_jordanBoundaryMean {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν)
    (hν : ν B = 1) {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    (hβ : Continuous β) (hf : Continuous f) (hc : HasCompactSupport f) :
    TendstoUniformly (jordanBoundaryMean F ν β f) (fun k => ∫ y, f (y,k) ∂μ) atTop := by
  let g : C(A × X,ℂ) := ⟨f,hf⟩
  have hg := curry_support F g hc
  have hi := g.curry.continuous.integrable_of_hasCompactSupport (μ := μ) hg
  have h := tendsto_jordanNormOneAverage F ν hB hν μ hD hμ g.curry.continuous hg
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨V,hV,hsub⟩ := Metric.tendsto_nhds.mp h ε hε
  filter_upwards [eventually_boundary_norm F hβ hV] with r hr k
  let t := splitIdele F (β k - 2*r)
  have hd : dist (jordanNormOneAverage F ν g.curry t) (∫ y, g.curry y ∂μ) < ε :=
    hsub (show t ∈ (fun t => (v t : ℝ≥0)) ⁻¹' V from hr k)
  rw [dist_eq_norm] at hd
  have he := ((jordanNormOneAverage F ν g.curry t - ∫ y, g.curry y ∂μ).norm_coe_le_norm k).trans_lt hd
  rw [ContinuousMap.sub_apply,jordanNormOneAverage,ContinuousMap.smul_apply,
    ContinuousMap.integral_apply (integrable_jordanNormOneValue F ν g.curry.continuous hg t),
    ContinuousMap.integral_apply hi] at he
  rw [dist_comm,dist_eq_norm]
  exact he

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Integrating over compact parameters preserves the shifted boundary limit. -/
theorem tendsto_integral_jordanBoundaryMean [SFinite ν] (κ : Measure X) [IsFiniteMeasure κ]
    {B : Set (↥I)} (hB : IsFundamentalDomain Γ B ν) (hν : ν B = 1)
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hμ : μ D = 1)
    (hβ : Continuous β) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun r => ∫ k, jordanBoundaryMean F ν β f r k ∂κ) atTop
      (𝓝 (∫ k, ∫ y, f (y,k) ∂μ ∂κ)) := by
  let g := fun k => ∫ y, f (y,k) ∂μ
  have hg : Continuous g := continuous_additive_mean F μ hf hc
  have h := tendstoUniformly_jordanBoundaryMean F ν μ hB hν hD hμ hβ hf hc
  refine tendsto_integral_filter_of_dominated_convergence (fun k => ‖g k‖ + 1) ?_ ?_
    ((hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
      (integrable_const _)) (Eventually.of_forall h.tendsto_at)
  · refine Eventually.of_forall fun r => ?_
    let t := fun k => splitIdele F (β k - 2*r)
    have ht : Continuous t := (continuous_splitIdele F).comp (hβ.sub continuous_const)
    have hu : Continuous (fun p : X × (↥I) => f ((t p.1).val * jordanNormOneValue F p.2,p.1)) :=
      hf.comp ((((Units.continuous_val.comp ht).comp continuous_fst).mul
        ((continuous_jordanNormOneValue F).comp continuous_snd)).prodMk continuous_fst)
    have hw : Continuous (fun k => ((v (t k) : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp ((v).continuous.comp ht))
    exact (hw.stronglyMeasurable.smul (hu.stronglyMeasurable.integral_prod_right' (ν := ν))).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp h 1 one_pos] with r hr
    refine Eventually.of_forall fun k => ?_
    have hd : dist (g k) (jordanBoundaryMean F ν β f r k) < 1 := hr k
    rw [dist_comm,dist_eq_norm] at hd
    exact (norm_le_norm_sub_add _ (g k)).trans (by linarith)

end Langlands.KazhdanPatterson.RankTwoMoments
