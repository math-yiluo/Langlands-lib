import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Bounded evaluation and common level sets -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace Langlands.Analysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Subalgebra ℂ (X → ℂ)} {s : X}

/-- Evaluation on a test algebra is bounded for the square integral seminorm. -/
def HasBoundedSquareEvaluation (μ : Measure X) (A : Subalgebra ℂ (X → ℂ)) (s : X) : Prop :=
  ∃ C : ℝ, ∀ f ∈ A, ‖f s‖ ^ 2 ≤ C * ∫ x, ‖f x‖ ^ 2 ∂μ

variable [IsFiniteMeasure μ]

private theorem no_countable_cover (h : HasBoundedSquareEvaluation μ A s)
    {J : Type*} [Countable J] (p : J → X → ℂ) (ha : ∀ i, p i ∈ A)
    (hm : ∀ i, Measurable (p i)) (hs : ∀ i, 1 ≤ ‖p i s‖)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖p i x‖ ≤ 1) : ¬ ∀ᵐ x ∂μ, ∃ i, ‖p i x‖ < 1 := by
  classical
  intro hcov
  obtain ⟨C, hC⟩ := h
  let P (k : Finset J × ℕ) := (∏ i ∈ k.1, p i) ^ k.2
  have he (k : Finset J × ℕ) (x : X) : ‖P k x‖ = (∏ i ∈ k.1, ‖p i x‖) ^ k.2 := by
    simp only [P, Pi.pow_apply, Finset.prod_apply, norm_pow, norm_prod]
  have hl (k : Finset J × ℕ) : 1 ≤ C * ∫ x, ‖P k x‖ ^ 2 ∂μ := by
    refine le_trans ?_ (hC (P k) (pow_mem (prod_mem fun i _ => ha i) _))
    rw [he]
    exact one_le_pow₀ (one_le_pow₀ (Finset.one_le_prod₀ fun i _ => hs i))
  have hb' := eventually_countable_forall.mpr hb
  have ht : Tendsto (fun k => ∫ x, ‖P k x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ?_)
      (integrable_const _) ?_
    · simp only [he]
      exact (((Finset.measurable_prod _ fun i _ => (hm i).norm).pow_const _).pow_const _).aestronglyMeasurable
    · filter_upwards [hb'] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _), he]
      exact pow_le_one₀ (by positivity)
        (pow_le_one₀ (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hx i)))
    filter_upwards [hb', hcov] with x hx hxi
    obtain ⟨i, hi⟩ := hxi
    have ht : Tendsto (fun k : Finset J × ℕ => k.2) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop ((∅ : Finset J), n)).mono fun _ hk => hk.2
    have hz : Tendsto (fun k => ‖P k x‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hi).comp ht)
      filter_upwards [eventually_ge_atTop (({i} : Finset J), (0 : ℕ))] with k hk
      rw [he]
      apply pow_le_pow_left₀ (by positivity)
      simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
        hk.1 (fun j _ => norm_nonneg (p j x)) (fun j _ _ => hx j)
    simpa using hz.pow 2
  have heq := ge_of_tendsto (ht.const_mul C) (Eventually.of_forall hl)
  exact not_le.mpr one_pos (by simpa only [mul_zero] using heq)

variable [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]

/-- No conull set can be covered by the strict contraction loci of continuous
tests bounded by one almost everywhere and of norm at least one at the target. -/
theorem HasBoundedSquareEvaluation.exists_common_point (h : HasBoundedSquareEvaluation μ A s)
    {J : Type*} (p : J → X → ℂ) (ha : ∀ i, p i ∈ A)
    (hc : ∀ i, Continuous (p i)) (hs : ∀ i, 1 ≤ ‖p i s‖)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖p i x‖ ≤ 1) {Q : X → Prop} (hq : ∀ᵐ x ∂μ, Q x) :
    ∃ x, Q x ∧ ∀ i, 1 ≤ ‖p i x‖ := by
  classical
  let U (i : J) := {x | ‖p i x‖ < 1}
  obtain ⟨T, ht, he⟩ := isOpen_iUnion_countable U fun i => isOpen_lt (hc i).norm continuous_const
  let := ht.to_subtype
  by_contra! hn
  apply no_countable_cover h (fun i : T => p i) (fun i => ha i) (fun i => (hc i).measurable)
    (fun i => hs i) (fun i => hb i)
  filter_upwards [hq] with x hx
  have hx' : x ∈ ⋃ i, U i := Set.mem_iUnion.mpr (hn x hx)
  rw [← he] at hx'
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
  exact ⟨⟨i, hi⟩, hxi⟩

private theorem peak_bound (z : ℂ) (B : ℝ) (w : ℝ) (hw : |w - z.re| < B) :
    ‖(B : ℂ) ^ 2 - ((w : ℂ) - z.re) ^ 2‖ ≤ ‖(B : ℂ) ^ 2 - (z - z.re) ^ 2‖ ∧
    (‖(B : ℂ) ^ 2 - (z - z.re) ^ 2‖ ≤ ‖(B : ℂ) ^ 2 - ((w : ℂ) - z.re) ^ 2‖ → (w : ℂ) = z) := by
  have hz : (B : ℂ) ^ 2 - (z - z.re) ^ 2 = ((B ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two]
  have hw' : 0 ≤ B ^ 2 - (w - z.re) ^ 2 := by nlinarith [sq_abs (w - z.re), abs_nonneg (w - z.re)]
  rw [hz, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw',
    Real.norm_of_nonneg (by positivity)]
  refine ⟨by nlinarith [sq_nonneg (w - z.re)], fun h => ?_⟩
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    nlinarith [sq_nonneg z.im]
  · simp only [Complex.ofReal_im]
    nlinarith [sq_nonneg (w - z.re)]

/-- For any family of continuous tests real and uniformly bounded on a common
conull set, evaluation at `s` has the same joint values as some point of that set. -/
theorem HasBoundedSquareEvaluation.exists_eq (h : HasBoundedSquareEvaluation μ A s)
    {J : Type*} (p : J → X → ℂ) (ha : ∀ i, p i ∈ A) (hc : ∀ i, Continuous (p i))
    {Q : X → Prop} (hq : ∀ᵐ x ∂μ, Q x)
    (hb : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ x, Q x → ∃ w : ℝ, p i x = w ∧ |w - (p i s).re| < B) :
    ∃ x, Q x ∧ ∀ i, p i x = p i s := by
  choose B hB hb using hb
  let b (i : J) (x : X) := (B i : ℂ) ^ 2 - (p i x - (p i s).re) ^ 2
  have hne (i : J) : b i s ≠ 0 := by
    have hpos : 0 < (b i s).re := by
      simp only [b, pow_two, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im]
      nlinarith [hB i]
    exact fun e => (ne_of_gt hpos) (congrArg Complex.re e)
  let q (i : J) (x : X) := b i x / b i s
  have ha' (i : J) : q i ∈ A := by
    have he : b i ∈ A := A.sub_mem (A.algebraMap_mem ((B i : ℂ) ^ 2))
      (A.pow_mem (A.sub_mem (ha i) (A.algebraMap_mem ((p i s).re : ℂ))) 2)
    have he' : q i = (b i s)⁻¹ • b i := by ext x; simp [q, div_eq_mul_inv, mul_comm]
    rw [he']
    exact A.smul_mem he _
  have he (i : J) (x : X) (hx : Q x) : ‖b i x‖ ≤ ‖b i s‖ ∧ (‖b i s‖ ≤ ‖b i x‖ → p i x = p i s) := by
    obtain ⟨w, hw, hw'⟩ := hb i x hx
    unfold b
    rw [hw]
    exact peak_bound _ _ _ hw'
  obtain ⟨x, hx, ht⟩ := h.exists_common_point q ha' (fun i => by unfold q b; fun_prop)
    (fun i => by simp [q, hne i]) (fun i => hq.mono fun x hx => by
      unfold q
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hne i))]
      exact (he i x hx).1) hq
  refine ⟨x, hx, fun i => (he i x hx).2 ?_⟩
  have hi := ht i
  unfold q at hi
  rwa [norm_div, one_le_div (norm_pos_iff.mpr (hne i))] at hi

end Langlands.Analysis
