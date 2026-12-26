import Langlands.Analysis.ThresholdTailGram
import Langlands.Analysis.ExponentialTailStrip
import Mathlib.MeasureTheory.Function.L2Space

/-! # Moving cutoffs for a sum of exponential modes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Langlands.Analysis

variable {I J E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Exponential tails with the exact mixed-cutoff pairing exist in the space of
square-integrable boundary-valued functions on the real line. -/
theorem exists_exponentialTails {b : I → B} {d : I → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ w : ℝ → I → Lp B 2 (volume : Measure ℝ), HasExponentialTails w b d := by
  let f (i : I) (t : ℝ) := Real.exp (-d i * t) • b i
  let g (a : ℝ) (i : I) := (Ioi a).indicator (f i)
  have hg (a : ℝ) (i : I) : MemLp (g a i) 2 volume := by
    rw [show g a i = (Ioi a).indicator (f i) from rfl,
      memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
      memLp_two_iff_integrable_sq_norm (show Continuous (f i) by unfold f; fun_prop).aestronglyMeasurable]
    have hr := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (hd i) (hd i))) a
    refine (hr.mul_const (‖b i‖ ^ 2)).congr (Eventually.of_forall fun t => ?_)
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      sq (Real.exp _), ← Real.exp_add, neg_add, add_mul]
  let w (a : ℝ) (i : I) := (hg a i).toLp (g a i)
  refine ⟨w, hd, fun a _ c _ i k => ?_⟩
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(hg a i).coeFn_toLp, (hg c k).coeFn_toLp] with t hi hk
  dsimp only [w]
  rw [hi, hk]
  by_cases ha : a < t
  · by_cases hc : c < t
    · have hm : max a c < t := max_lt ha hc
      simp only [g, f, indicator, mem_Ioi, ha, hc, hm, ite_true,
        inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul, ← Real.exp_add,
        neg_add, add_mul, add_comm]
    · simp [g, indicator, max_lt_iff, hc]
  · simp [g, indicator, max_lt_iff, ha]

variable [Fintype J]

/-- A finite set of orthogonal threshold components per row, with pairings
for the actual tails at arbitrary nonnegative cutoffs. -/
def HasThresholdExpansion (w : ℝ → I → E) (b : J → I → B) (s : I → ℝ)
    (q : J → ℝ) (d : J → I → ℝ) : Prop :=
  (∀ j i, 0 < d j i) ∧ (∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j) ∧
  (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0) ∧
  ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → ∀ i k,
    ⟪w a i, w c k⟫_ℂ = ∑ j, ∫ t in Ioi (max a c),
      Real.exp (-(d j i + d j k) * t) • ⟪b j i, b j k⟫_ℂ

namespace HasThresholdExpansion

variable {w : ℝ → I → E} {b : J → I → B} {s : I → ℝ} {q : J → ℝ} {d : J → I → ℝ}
  (h : HasThresholdExpansion w b s q d)
local notation "β" => (fun i => ∑ j, b j i)
local notation "β'" => (fun a : J × I => b (Prod.fst a) (Prod.snd a))
local notation "δ'" => (fun a : J × I => d (Prod.fst a) (Prod.snd a))
local notation "Z" => Lp B 2 (volume : Measure ℝ)
local notation "L" => Fintype.linearCombination ℂ

include h

/-- The Gram splitting required by the compressed energy comparison. -/
theorem gram {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] {p : I → P} {e : I → E}
    (hp : ∀ i k, ⟪e i, e k⟫_ℂ = ⟪p i, p k⟫_ℂ + ⟪w 0 i, w 0 k⟫_ℂ) :
    ∃ z : J → I → Z, HasThresholdTailGram e p z b s q d := by
  choose z hz using fun j => exists_exponentialTails (b := b j) (h.1 j)
  refine ⟨fun j => z j 0, fun i k => ?_, fun j => (hz j).cauchyTail,
    fun j i hi => h.2.1 j i ?_, h.2.2.1⟩
  · rw [hp, h.2.2.2 0 le_rfl 0 le_rfl]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ((hz j).2 0 le_rfl 0 le_rfl i k).symm)
  intro he
  have hv := (hz j).cauchyTail.2 i i
  rw [he, inner_zero_left] at hv
  have ha := (mul_eq_zero.mp hv.symm).resolve_left (by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (h.1 j i) (h.1 j i)).ne')
  exact hi (inner_self_eq_zero.mp ha)

variable [Fintype I]

private theorem model_pairing {z : ℝ → J × I → Z} (hz : HasExponentialTails z β' δ')
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (x : I → ℂ) :
    let y := fun r : J × I => x r.2
    ⟪L (w a) x, L (w c) x⟫_ℂ = ⟪L (z a) y, L (z c) y⟫_ℂ := by
  classical
  intro y
  have he (t : ℝ) : L (z t) y = L (fun i => ∑ j, z t (j,i)) x := by
    simp only [Fintype.linearCombination_apply, Fintype.sum_prod_type, y, Finset.smul_sum]
    exact Finset.sum_comm
  have hp (i k : I) : ⟪w a i, w c k⟫_ℂ = ⟪∑ j, z a (j,i), ∑ l, z c (l,k)⟫_ℂ := by
    rw [h.2.2.2 a ha c hc, inner_sum]
    simp only [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · exact (hz.2 a ha c hc (j,i) (j,k)).symm
    · intro l _ hlj
      rw [hz.2 a ha c hc (l,i) (j,k)]
      simp only [h.2.2.1 l j hlj, smul_zero, integral_zero]
    · simp
  rw [he, he]
  simp only [Fintype.linearCombination_apply]
  rw [inner_sum, inner_sum (f := fun k => x k • ∑ j, z c (j,k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_inner, sum_inner (f := fun i => x i • ∑ j, z a (j,i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, hp, inner_smul_left, inner_smul_right]

/-- A single cancellation for the total boundary gives a cubic norm-square
estimate on a strip, even with several terms per row. -/
theorem strip_bound (x : I → ℂ) (hx : L β x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → ‖L (w 0) x - L (w a) x‖ ^ 2 ≤ C * a ^ 3 := by
  obtain ⟨z, hz⟩ := exists_exponentialTails (b := β') (d := δ') (fun r => h.1 _ _)
  let y (r : J × I) := x r.2
  have hy : L β' y = 0 := by
    rw [← hx]
    simp only [Fintype.linearCombination_apply, Fintype.sum_prod_type, y, Finset.smul_sum]
    exact Finset.sum_comm
  obtain ⟨C, hC, hc⟩ := hz.strip_bound y hy
  refine ⟨C, hC, fun a ha => ?_⟩
  have heq : ‖L (w 0) x - L (w a) x‖ ^ 2 = ‖L (z 0) y - L (z a) y‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, h.model_pairing hz le_rfl le_rfl x,
      h.model_pairing hz le_rfl ha x, h.model_pairing hz ha le_rfl x, h.model_pairing hz ha ha x, y]
  exact heq.trans_le (hc a ha)

/-- Suppose shifting the cutoff by `A * |t|` makes each tail orthogonal to
both the subspace and its time-`t` translate. On zero-boundary combinations
this shift gives the required approximation with error `o(|t|)`. -/
theorem negligibleBoundary {S : Submodule ℂ E} {T : ℝ → E → E}
    (h0 : ∀ i, w 0 i ∈ Sᗮ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w (A * |t|) i ∈ Sᗮ ∧
      ∀ y ∈ S, ⟪w (A * |t|) i, T t y⟫_ℂ = 0)
    (x : I → ℂ) (hx : L β x = 0) : HasNegligibleBoundary S T (L (w 0) x) := by
  have hm (a : ℝ) (ha : ∀ i, w a i ∈ Sᗮ) : L (w a) x ∈ Sᗮ := by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ha i)
  refine ⟨hm 0 h0, fun ε hε => ?_⟩
  obtain ⟨C, -, hC⟩ := h.strip_bound x hx
  have ht : Tendsto (fun t : ℝ => C * A ^ 3 * |t|) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => C * A ^ 3 * |t|) 0 by fun_prop).tendsto
  filter_upwards [hs, ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht' hlt
  refine ⟨L (w (A * |t|)) x, hm _ fun i => (ht' i).1, ?_, ?_⟩
  · intro y hy
    simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left,
      fun i => (ht' i).2 y hy, mul_zero, Finset.sum_const_zero]
  · apply le_of_sq_le_sq _ (by positivity)
    refine (hC _ (mul_nonneg hA (abs_nonneg t))).trans ?_
    change C * A ^ 3 * |t| < ε ^ 2 at hlt
    rw [mul_pow ε, show C * (A * |t|) ^ 3 = C * A ^ 3 * |t| * |t| ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)

end HasThresholdExpansion
end Langlands.Analysis
