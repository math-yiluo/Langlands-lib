import Langlands.Analysis.ThresholdExpansion

/-! # Exponential boundary terms with different cutoff speeds -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Langlands.Analysis

variable {I J E B : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- A truncation moving by `a` cuts the `j`th normal coordinate at `v j * a`.
The spectral relation uses decay in the normal coordinate itself. -/
def HasMovingThresholdExpansion (w : ℝ → I → E) (b : J → I → B) (s : I → ℝ)
    (q v : J → ℝ) (d : J → I → ℝ) : Prop :=
  (∀ j, 0 ≤ v j) ∧ (∀ j i, 0 < d j i) ∧ (∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j) ∧
  (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0) ∧
  ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → ∀ i k,
    ⟪w a i, w c k⟫_ℂ = ∑ j, ∫ t in Ioi (v j * max a c),
      Real.exp (-(d j i + d j k) * t) • ⟪b j i, b j k⟫_ℂ

namespace HasMovingThresholdExpansion

variable {w : ℝ → I → E} {b : J → I → B} {s : I → ℝ} {q v : J → ℝ} {d : J → I → ℝ}
  (h : HasMovingThresholdExpansion w b s q v d)
local notation "L" => Fintype.linearCombination ℂ
local notation "β" => (fun i => ∑ j, b j i)
local notation "Z" => Lp B 2 (volume : Measure ℝ)

include h

private theorem model {z : J → ℝ → I → Z} (hz : ∀ j, HasExponentialTails (z j) (b j) (d j))
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (i k : I) :
    ⟪w a i, w c k⟫_ℂ = ∑ j, ⟪z j (v j * a) i, z j (v j * c) k⟫_ℂ := by
  rw [h.2.2.2.2 a ha c hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hz j).2 _ (mul_nonneg (h.1 j) ha) _ (mul_nonneg (h.1 j) hc), mul_max_of_nonneg _ _ (h.1 j)]


/-- At the starting point the speeds disappear from the compressed energy comparison. -/
theorem gram {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] {p : I → P} {e : I → E}
    (hp : ∀ i k, ⟪e i, e k⟫_ℂ = ⟪p i, p k⟫_ℂ + ⟪w 0 i, w 0 k⟫_ℂ)
    {z : J → ℝ → I → Z} (hz : ∀ j, HasExponentialTails (z j) (b j) (d j)) :
    HasThresholdTailGram e p (fun j => z j 0) b s q d := by
  refine ⟨fun i k => ?_, fun j => (hz j).cauchyTail, fun j i hi => h.2.2.1 j i ?_, h.2.2.2.1⟩
  · simp only [hp, h.model hz (a := 0) (c := 0) le_rfl le_rfl, mul_zero]
  intro he
  have hv := (hz j).cauchyTail.2 i i
  rw [he, inner_zero_left] at hv
  have ha := (mul_eq_zero.mp hv.symm).resolve_left (by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (h.2.1 j i) (h.2.1 j i)).ne')
  exact hi (inner_self_eq_zero.mp ha)

variable [Fintype I]

private theorem model_sum {z : J → ℝ → I → Z} (hz : ∀ j, HasExponentialTails (z j) (b j) (d j))
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (x : I → ℂ) :
    ⟪L (w a) x, L (w c) x⟫_ℂ = ∑ j, ⟪L (z j (v j * a)) x, L (z j (v j * c)) x⟫_ℂ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, h.model hz ha hc, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Each component contributes its strip constant multiplied by the cube of its speed. -/
theorem strip_bound (x : I → ℂ) (hx : L β x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → ‖L (w 0) x - L (w a) x‖ ^ 2 ≤ C * a ^ 3 := by
  choose z hz using fun j => exists_exponentialTails (b := b j) (h.2.1 j)
  have hg := h.gram (e := w 0) (p := fun _ => (0 : E)) (fun i k => by simp) hz
  choose C hC hc using fun j => (hz j).strip_bound x (hg.cancel hx j)
  refine ⟨∑ j, C j * v j ^ 3, Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hC j) (pow_nonneg (h.1 j) _)), fun a ha => ?_⟩
  have heq : ‖L (w 0) x - L (w a) x‖ ^ 2 =
      ∑ j, ‖L (z j 0) x - L (z j (v j * a)) x‖ ^ 2 := by
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      h.model_sum hz le_rfl le_rfl x, h.model_sum hz le_rfl ha x, h.model_sum hz ha le_rfl x,
      h.model_sum hz ha ha x, mul_zero, map_sub, map_sum, Finset.sum_sub_distrib]
  rw [heq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc, ← mul_pow]
  exact hc j _ (mul_nonneg (h.1 j) ha)
/-- Orthogonality beyond a linearly moving cutoff implies the required small error. -/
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

end HasMovingThresholdExpansion
end Langlands.Analysis
