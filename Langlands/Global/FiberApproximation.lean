import Langlands.Global.FiberRiesz
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Approximation of real tests with continuous densities -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology Filter
open scoped CompactlySupported

namespace Langlands.Global.WeilSiegel

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {q : X → Y} {μ : Measure X} {ρ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure]
    {f g w : C_c(X, ℝ)} {D E W : C_c(Y, ℝ)}

/-- The weighted pushforward has a continuous compactly supported real density. -/
def HasRealTestDensity (q : X → Y) (μ : Measure X) (ρ : Measure Y) (f : C_c(X, ℝ)) : Prop :=
  ∃ D, IsRealTestDensity q μ ρ f D

omit [BorelSpace X] [BorelSpace Y] [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    [ρ.IsOpenPosMeasure] in
theorem HasRealTestDensity.smul (h : HasRealTestDensity q μ ρ f) (a : ℝ) :
    HasRealTestDensity q μ ρ (a • f) := by
  obtain ⟨D,hD⟩ := h
  exact ⟨_,hD.smul a⟩

omit [ρ.IsOpenPosMeasure] in
theorem HasRealTestDensity.sum {ι : Type*} (hq : Continuous q) (s : Finset ι)
    (F : ι → C_c(X, ℝ)) (h : ∀ i ∈ s, HasRealTestDensity q μ ρ (F i)) :
    HasRealTestDensity q μ ρ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,fun k _ => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨D,hD⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨E,hE⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨_,hD.add hE hq⟩

theorem IsRealTestDensity.mono (hf : IsRealTestDensity q μ ρ f D)
    (hg : IsRealTestDensity q μ ρ g E) (hq : Continuous q) (h : f ≤ g) : D ≤ E := by
  have hp := (hg.add (hf.smul (-1)) hq).nonneg (by
    intro x
    change 0 ≤ g x + -1 * f x
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (show f x ≤ g x from h x))
  intro y
  have he : 0 ≤ E y + -1 * D y := hp y
  change D y ≤ E y
  linarith

theorem IsRealTestDensity.dist_le (hf : IsRealTestDensity q μ ρ f D)
    (hg : IsRealTestDensity q μ ρ g E) (hw : IsRealTestDensity q μ ρ w W)
    (hq : Continuous q) {a : ℝ} (h : ∀ x, dist (f x) (g x) ≤ a * w x) (y : Y) :
    dist (D y) (E y) ≤ a * W y := by
  have h₁ : f ≤ g + a • w := by
    intro x
    change f x ≤ g x + a * w x
    linarith [(abs_le.mp (Real.dist_eq _ _ ▸ h x)).2]
  have h₂ : g ≤ f + a • w := by
    intro x
    change g x ≤ f x + a * w x
    linarith [(abs_le.mp (Real.dist_eq _ _ ▸ h x)).1]
  have h₃ : D y ≤ E y + a * W y := hf.mono (hg.add (hw.smul a) hq) hq h₁ y
  have h₄ : E y ≤ D y + a * W y := hg.mono (hf.add (hw.smul a) hq) hq h₂ y
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem limit_of_dist_le [T2Space Y] (F : ℕ → C_c(Y, ℝ)) (W : C_c(Y, ℝ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hpos : ∀ n, 0 ≤ δ n)
    (h : ∀ m n y, dist (F m y) (F n y) ≤ (δ m + δ n) * W y) :
    ∃ D : C_c(Y, ℝ), ∀ n y, dist (F n y) (D y) ≤ δ n * W y := by
  obtain ⟨M,hM⟩ := W.hasCompactSupport.isCompact.bddAbove_image W.continuous.continuousOn
  have hb (y : Y) : W y ≤ max M 0 := by
    by_cases hy : y ∈ tsupport W
    · exact (hM (mem_image_of_mem W hy)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy]; exact le_max_right _ _
  have hc : UniformCauchySeqOn (fun n => ⇑(F n)) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have ht : Tendsto (fun n => δ n * max M 0) atTop (𝓝 0) := by
      simpa using hδ.mul_const (max M 0)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun m hm n hn y _ => (h m n y).trans_lt ?_⟩
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb y) (add_nonneg (hpos m) (hpos n)))
    rw [add_mul]
    exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)
  choose D hD using fun y => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ y))
  have hcont : Continuous D := continuousOn_univ.mp <|
    (hc.tendstoUniformlyOn_of_tendsto (f := D) fun y _ => hD y).continuousOn
      (Eventually.frequently (Eventually.of_forall fun n => (F n).continuous.continuousOn))
  have he (n : ℕ) (y : Y) : dist (F n y) (D y) ≤ δ n * W y := by
    have ht : Tendsto (fun m => (δ n + δ m) * W y) atTop (𝓝 (δ n * W y)) := by
      simpa using (hδ.const_add (δ n)).mul_const (W y)
    exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hD y)) ht
      (Eventually.of_forall fun m => h n m y)
  refine ⟨⟨⟨D,hcont⟩,?_⟩,he⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((F 0).hasCompactSupport.isCompact.union W.hasCompactSupport.isCompact)
  intro y hy
  by_contra hmem
  have hy₀ := image_eq_zero_of_notMem_tsupport (show y ∉ tsupport (F 0) from fun t => hmem (.inl t))
  have hyW := image_eq_zero_of_notMem_tsupport (show y ∉ tsupport W from fun t => hmem (.inr t))
  have hd := he 0 y
  rw [hyW, mul_zero, dist_le_zero] at hd
  exact hy (hd.symm.trans hy₀)

private theorem weighted_integral_tendsto (F : ℕ → C_c(X, ℝ)) (f w : C_c(X, ℝ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hw : 0 ≤ w)
    (h : ∀ n x, dist (F n x) (f x) ≤ δ n * w x) {k : X → ℝ} (hk : Continuous k) :
    Tendsto (fun n => ∫ x, F n x * k x ∂μ) atTop (𝓝 (∫ x, f x * k x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => (‖f x‖ + w x) * ‖k x‖)
  · exact Eventually.of_forall fun n => ((F n).continuous.mul hk).aestronglyMeasurable
  · filter_upwards [hδ.eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have he := (h n x).trans (mul_le_of_le_one_left (show 0 ≤ w x from hw x) (le_of_lt hn))
    rw [add_comm]
    exact (norm_le_norm_sub_add (F n x) (f x)).trans (add_le_add_left (by rwa [← dist_eq_norm]) _)
  · exact ((f.continuous.norm.add w.continuous).mul hk.norm).integrable_of_hasCompactSupport
      ((f.hasCompactSupport.norm.add w.hasCompactSupport).mul_right)
  · refine Eventually.of_forall fun x => Tendsto.mul ?_ tendsto_const_nhds
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => h n x) ?_
    simpa using hδ.mul_const (w x)

/-- A common positive test with density controls passage to the limit in both spaces. -/
theorem HasRealTestDensity.of_approximation [T2Space Y]
    (hw : HasRealTestDensity q μ ρ w) (hw₀ : 0 ≤ w) (hq : Continuous q)
    (f : C_c(X, ℝ)) (ha : ∀ ε : ℝ, 0 < ε → ∃ g, HasRealTestDensity q μ ρ g ∧
      ∀ x, dist (g x) (f x) ≤ ε * w x) :
    HasRealTestDensity q μ ρ f := by
  obtain ⟨W,hw⟩ := hw
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hG₀ hF using fun n => ha (δ n) (hp n)
  unfold HasRealTestDensity at hG₀
  choose F hG using hG₀
  obtain ⟨D,hD⟩ := limit_of_dist_le F W ht (fun n => (hp n).le) (by
    intro m n y
    apply (hG m).dist_le (hG n) hw hq _ y
    intro x
    rw [add_mul]
    exact (dist_triangle_right _ _ (f x)).trans (add_le_add (hF m x) (hF n x)))
  refine ⟨D,fun k hk => ?_⟩
  have h₁ := weighted_integral_tendsto (μ := μ) G f w ht hw₀ hF (hk.comp hq)
  have h₂ := weighted_integral_tendsto (μ := ρ) F D W ht (hw.nonneg hw₀) hD hk
  exact tendsto_nhds_unique (h₁.congr (fun n => hG n k hk)) h₂

end Langlands.Global.WeilSiegel
