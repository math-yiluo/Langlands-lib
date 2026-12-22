import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanLatticeAverage
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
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
variable {E : Type} [NormedAddCommGroup E]

/-- The sum on the nonzero rational points of the idèle translate. -/
def jordanTheta (f : A → E) (t : Ideles F) : E := ∑' a : Fˣ, f (t.val * d a.val)

theorem jordanTheta_eq_sub [CompleteSpace E] {f : A → E} (hc : HasCompactSupport f) (t : Ideles F) :
    jordanTheta F f t = jordanLatticeSum F f t 0 - f 0 := by
  have hs := summable_jordanLatticeSum F hc t 0
  simp only [add_zero] at hs
  have he := hs.tsum_subtype_add_tsum_subtype_compl {(0 : F)}
  rw [tsum_eq_single (⟨0,rfl⟩ : ({0} : Set F)) (fun x hx => (hx (Subsingleton.elim _ _)).elim)] at he
  change f (t.val * d 0) + _ = _ at he
  rw [map_zero,mul_zero] at he
  have hu : jordanTheta F f t = ∑' q : ((({0} : Set F)ᶜ) : Set F), f (t.val * d q.val) :=
    (unitsEquivNeZero (G₀ := F)).tsum_eq (fun q => f (t.val * d q.val))
  rw [hu,jordanLatticeSum]
  simp only [add_zero,← he,add_sub_cancel_left]

private theorem translation_majorant {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ g : A → ℝ, Continuous g ∧ HasCompactSupport g ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ b in 𝓝 (0 : A), ∀ y, ‖f (y - b) - f y‖ ≤ δ * g y := by
  obtain ⟨V,hV,h0⟩ := exists_compact_mem_nhds (0 : A)
  let C := tsupport f ∪ (fun p : A × A => p.1 + p.2) '' (tsupport f ×ˢ V)
  have hC : IsCompact C := hc.union ((hc.prod hV).image (continuous_fst.add continuous_snd))
  obtain ⟨g,hg,_,hgc,hpos⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty
    (by simp)
  refine ⟨g,g.continuous,hgc,fun δ hδ => ?_⟩
  have he : ∀ᶠ b in 𝓝 (0 : A), ∀ y ∈ C, ‖f (y - b) - f y‖ ≤ δ := by
    apply hC.eventually_forall_of_forall_eventually
    intro y _
    have ha : Continuous (fun p : A × A => ‖f (p.2 - p.1) - f p.2‖) :=
      ((hf.comp (continuous_snd.sub continuous_fst)).sub (hf.comp continuous_snd)).norm
    exact ha.continuousAt.eventually (ge_mem_nhds (by simpa using hδ))
  filter_upwards [h0,he] with b hb he y
  by_cases hy : y ∈ C
  · rw [hg hy,Pi.one_apply,mul_one]
    exact he y hy
  have hy' : f y = 0 := by
    by_contra h
    exact hy (Or.inl (subset_tsupport f h))
  have hb' : f (y - b) = 0 := by
    by_contra h
    exact hy (Or.inr ⟨(y-b,b),⟨subset_tsupport f h,hb⟩,sub_add_cancel y b⟩)
  rw [hy',hb',sub_zero,norm_zero]
  exact mul_nonneg hδ.le (hpos y).1

variable [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
private theorem bound_jordanLatticeSum {f : A → E} (hc : HasCompactSupport f)
    {g : A → ℝ} (hg : HasCompactSupport g) {δ : ℝ} {t : Ideles F} {x : A} {a : F}
    (h : ∀ y, ‖f (y - t.val * (d a + x)) - f y‖ ≤ δ * g y) :
    ‖jordanLatticeSum F f t 0 - jordanLatticeSum F f t x‖ ≤ δ * jordanLatticeSum F g t x := by
  let u := fun q : F => f (t.val * (d q + 0))
  let w := fun q : F => f (t.val * (d q + x))
  let e := Equiv.addRight (-a)
  have hu : Summable u := summable_jordanLatticeSum F hc t 0
  have hw : Summable w := summable_jordanLatticeSum F hc t x
  have hv := (summable_jordanLatticeSum F hg t x).mul_left δ
  have hb (q : F) : ‖u (e q) - w q‖ ≤ δ * g (t.val * (d q + x)) := by
    have he : t.val * (d q + x) - t.val * (d a + x) = t.val * (d (e q) + 0) := by
      change _ = t.val * (d (q + -a) + 0)
      rw [← mul_sub,add_sub_add_right_eq_sub,map_add,map_neg,sub_eq_add_neg,add_zero]
    simpa only [he] using h (t.val * (d q + x))
  have hs := Summable.of_nonneg_of_le (fun q => norm_nonneg _) hb hv
  change ‖(∑' q, u q) - ∑' q, w q‖ ≤ δ * ∑' q, g (t.val * (d q + x))
  have heu : Summable (fun q => u (e q)) := hu.comp_injective e.injective
  rw [← e.tsum_eq u,← heu.tsum_sub hw,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hv)

/-- Uniform Riemann summation in the full small-norm idèle filter. -/
theorem tendsto_jordanLatticeSum (μ : Measure A) [IsAddHaarMeasure μ]
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hvol : μ D = 1)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : Ideles F => ((v t : ℝ≥0) : ℝ) • jordanLatticeSum F f t 0)
      (comap (fun t => (v t : ℝ≥0)) (𝓝 0)) (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨g,hg,hgc,hb⟩ := translation_majorant F hf hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_pos_mul_lt hε (∫ y, g y ∂μ)
  filter_upwards [eventually_small_adele_representatives F (hb δ hδ)] with t ht
  have hv : 0 ≤ ((v t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  obtain ⟨hi,he⟩ := jordanLatticeSum_average F μ hD hf hc t
  obtain ⟨hi',he'⟩ := jordanLatticeSum_average F μ hD hg hgc t
  have hn : ‖∫ x in D, jordanLatticeSum F f t 0 - jordanLatticeSum F f t x ∂μ‖ ≤
      ∫ x in D, δ * jordanLatticeSum F g t x ∂μ := by
    apply norm_integral_le_of_norm_le (hi'.const_mul δ)
    exact Eventually.of_forall fun x => by
      obtain ⟨a,ha⟩ := ht x
      exact bound_jordanLatticeSum F hc hgc ha
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simp [hvol]⟩
  rw [integral_sub (integrable_const _) hi, setIntegral_const,measureReal_def,hvol,
    ENNReal.toReal_one,one_smul,integral_const_mul] at hn
  rw [dist_eq_norm,← he,← smul_sub,norm_smul,Real.norm_of_nonneg hv]
  refine (mul_le_mul_of_nonneg_left hn hv).trans_lt ?_
  rw [smul_eq_mul] at he'
  rw [mul_left_comm,he',mul_comm]
  exact hδε

theorem tendsto_jordanTheta (μ : Measure A) [IsAddHaarMeasure μ]
    {D : Set A} (hD : IsAddFundamentalDomain P D μ) (hvol : μ D = 1)
    {f : A → E} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : Ideles F => ((v t : ℝ≥0) : ℝ) • jordanTheta F f t)
      (comap (fun t => (v t : ℝ≥0)) (𝓝 0)) (𝓝 (∫ y, f y ∂μ)) := by
  have hr : Tendsto (fun t : Ideles F => ((v t : ℝ≥0) : ℝ))
      (comap (fun t => (v t : ℝ≥0)) (𝓝 0)) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_comap
  simp only [jordanTheta_eq_sub F hc,smul_sub]
  simpa only [zero_smul,sub_zero] using
    (tendsto_jordanLatticeSum F μ hD hvol hf hc).sub (hr.smul (tendsto_const_nhds (x := f 0)))

end Langlands.KazhdanPatterson.RankTwoMoments
