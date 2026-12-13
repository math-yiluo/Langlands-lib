import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # Limiting inner product norms from normalized Lᵖ norms -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Langlands.Analysis

private theorem midpoint_power {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ 2 ^ (q - 1) * (a ^ q + b ^ q) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hq

private theorem scalar_add_sub_rpow_le (x y : ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ‖x + y‖ ^ p + ‖x - y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have hq : 1 ≤ p / 2 := by linarith
  have hs (z : ℂ) : ‖z‖ ^ p = (‖z‖ ^ 2) ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hs, hs (x - y), hs x, hs y]
  refine (Real.add_rpow_le_rpow_add (sq_nonneg _) (sq_nonneg _) hq).trans ?_
  rw [parallelogram_law_with_norm ℂ, Real.mul_rpow (by norm_num) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (midpoint_power (sq_nonneg _) (sq_nonneg _) hq)
    (by positivity : 0 ≤ (2 : ℝ) ^ (p / 2))).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show p / 2 + (p / 2 - 1) = p - 1 by ring]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} {f g : Ω → ℂ}

private theorem power_integrable (hp : 0 < p) (hf : MemLp f (.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top

theorem lpNorm_rpow_eq_integral (hp : 0 < p) (hf : MemLp f (.ofReal p) μ) :
    lpNorm f (.ofReal p) μ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, Real.rpow_inv_rpow (by positivity) hp.ne']

/-- The upper Clarkson inequality for complex functions. -/
theorem lpNorm_add_sub_rpow_le (hp : 2 ≤ p) (hf : MemLp f (.ofReal p) μ)
    (hg : MemLp g (.ofReal p) μ) :
    lpNorm (f + g) (.ofReal p) μ ^ p + lpNorm (f - g) (.ofReal p) μ ^ p ≤
      2 ^ (p - 1) * (lpNorm f (.ofReal p) μ ^ p + lpNorm g (.ofReal p) μ ^ p) := by
  have hp' : 0 < p := by linarith
  rw [lpNorm_rpow_eq_integral hp' (hf.add hg), lpNorm_rpow_eq_integral hp' (hf.sub hg),
    lpNorm_rpow_eq_integral hp' hf, lpNorm_rpow_eq_integral hp' hg,
    ← integral_add (power_integrable hp' (hf.add hg)) (power_integrable hp' (hf.sub hg)),
    ← integral_add (power_integrable hp' hf) (power_integrable hp' hg), ← integral_const_mul]
  exact integral_mono ((power_integrable hp' (hf.add hg)).add (power_integrable hp' (hf.sub hg)))
    (((power_integrable hp' hf).add (power_integrable hp' hg)).const_mul _) fun x =>
      scalar_add_sub_rpow_le (f x) (g x) hp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A common choice of approach to the endpoint for all vectors. -/
abbrev lpEndpoint : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (2 : ℝ))

theorem eventually_two_lt : ∀ᶠ p in (lpEndpoint : Filter ℝ), 2 < p :=
  (eventually_mem_nhdsWithin (s := Ioi (2 : ℝ))).filter_mono (Ultrafilter.of_le (𝓝[>] (2 : ℝ)))

/-- A norm obtained by normalizing the Lᵖ norms at one vector and passing to the
endpoint. The parallelogram identity lets one apply `InnerProductSpace.ofNorm`. -/
structure LpLimitNorm (T : V →ₗ[ℂ] (Ω → ℂ)) (μ : Measure Ω) (v : V) where
  norm : Norm V
  core : @NormedSpace.Core ℂ V _ _ _ norm
  parallelogram : ∀ x y : V, norm.norm (x + y) * norm.norm (x + y) +
    norm.norm (x - y) * norm.norm (x - y) =
      2 * (norm.norm x * norm.norm x + norm.norm y * norm.norm y)
  tendsto : ∀ x, Tendsto (fun p : ℝ => lpNorm (T x) (.ofReal p) μ / lpNorm (T v) (.ofReal p) μ)
    (lpEndpoint : Filter ℝ) (𝓝 (norm.norm x))

private theorem limit_parallelogram (T : V →ₗ[ℂ] (Ω → ℂ)) (v : V)
    (hmem : ∀ x p, 2 < p → MemLp (T x) (.ofReal p) μ)
    (N : V → ℝ) (hN : ∀ x, Tendsto (fun p : ℝ =>
      lpNorm (T x) (.ofReal p) μ / lpNorm (T v) (.ofReal p) μ)
      (lpEndpoint : Filter ℝ) (𝓝 (N x)))
    (hsmul : ∀ c : ℂ, ∀ x, N (c • x) = ‖c‖ * N x) (x y : V) :
    N (x+y) * N (x+y) + N (x-y) * N (x-y) = 2 * (N x * N x + N y * N y) := by
  have ht : Tendsto id (lpEndpoint : Filter ℝ) (𝓝 (2 : ℝ)) :=
    (Ultrafilter.of_le _).trans nhdsWithin_le_nhds
  have hpow (z : V) := (hN z).rpow ht (Or.inr zero_lt_two)
  have hc := (tendsto_const_nhds (x := (2 : ℝ))).rpow
    (ht.sub (tendsto_const_nhds (x := (1 : ℝ)))) (Or.inl two_ne_zero)
  have hu (a b : V) : N (a+b) * N (a+b) + N (a-b) * N (a-b) ≤
      2 * (N a * N a + N b * N b) := by
    have H := le_of_tendsto_of_tendsto ((hpow (a+b)).add (hpow (a-b)))
      (hc.mul ((hpow a).add (hpow b))) (by
        filter_upwards [eventually_two_lt] with p hp
        simp only [id, map_add, map_sub, Real.div_rpow lpNorm_nonneg lpNorm_nonneg,
          ← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (lpNorm_add_sub_rpow_le hp.le (hmem a p hp) (hmem b p hp))
          (Real.rpow_nonneg lpNorm_nonneg _))
    norm_num [sq] at H
    exact H
  refine le_antisymm (hu x y) ?_
  have H := hu (x+y) (x-y)
  rw [show x+y+(x-y) = (2 : ℂ) • x by rw [two_smul]; abel,
    show x+y-(x-y) = (2 : ℂ) • y by rw [two_smul]; abel, hsmul, hsmul] at H
  norm_num at H
  linarith

/-- Mutual uniform domination by the Lᵖ norms of nonzero vectors guarantees
that the normalized limit exists along `lpEndpoint` and is positive definite. -/
theorem nonempty_lpLimitNorm (T : V →ₗ[ℂ] (Ω → ℂ)) (v : V) (hv : v ≠ 0)
    (hmem : ∀ x p, 2 < p → MemLp (T x) (.ofReal p) μ)
    (hpos : ∀ p, 2 < p → 0 < lpNorm (T v) (.ofReal p) μ)
    (hdom : ∀ x, x ≠ 0 → ∀ y, ∃ C : ℝ, ∀ p, 2 < p →
      lpNorm (T y) (.ofReal p) μ ≤ C * lpNorm (T x) (.ofReal p) μ) :
    Nonempty (LpLimitNorm T μ v) := by
  let r (x : V) (p : ℝ) := lpNorm (T x) (.ofReal p) μ / lpNorm (T v) (.ofReal p) μ
  have hex (x : V) : ∃ a : ℝ, Tendsto (r x) (lpEndpoint : Filter ℝ) (𝓝 a) := by
    obtain ⟨C,hC⟩ := hdom v hv x
    have he : ∀ᶠ p in (lpEndpoint : Filter ℝ), r x p ∈ Icc 0 C := by
      filter_upwards [eventually_two_lt] with p hp
      exact ⟨div_nonneg lpNorm_nonneg (hpos p hp).le, (div_le_iff₀ (hpos p hp)).mpr (hC p hp)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (lpEndpoint.map (r x)) he
    exact ⟨a,ha⟩
  choose N hN using hex
  have hs (c : ℂ) (x : V) : N (c • x) = ‖c‖ * N x := by
    apply tendsto_nhds_unique (hN _)
    apply ((hN x).const_mul ‖c‖).congr'
    exact Eventually.of_forall fun p => by simp [r, lpNorm_const_smul, mul_div_assoc]
  let : Norm V := ⟨N⟩
  refine ⟨⟨⟨N⟩, ?_, limit_parallelogram T v hmem N hN hs, hN⟩⟩
  refine { norm_nonneg := fun x => ?_, norm_smul := hs, norm_triangle := fun x y => ?_,
           norm_eq_zero_iff := fun x => ?_ }
  · exact ge_of_tendsto (hN x) (Eventually.of_forall fun p =>
      div_nonneg lpNorm_nonneg lpNorm_nonneg)
  · apply le_of_tendsto_of_tendsto (hN (x+y)) ((hN x).add (hN y))
    filter_upwards [eventually_two_lt] with p hp
    simp only [r, map_add, ← add_div]
    apply div_le_div_of_nonneg_right _ (hpos p hp).le
    apply lpNorm_add_le (hmem x p hp)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · change N x = 0 ↔ x = 0
    constructor
    · intro hx
      by_contra h
      obtain ⟨C,hC⟩ := hdom x h v
      have H : 1 ≤ C * N x := by
        apply ge_of_tendsto ((hN x).const_mul C)
        filter_upwards [eventually_two_lt] with p hp
        dsimp only [r]
        rw [← mul_div_assoc, le_div_iff₀ (hpos p hp), one_mul]
        exact hC p hp
      norm_num [hx] at H
    · rintro rfl
      apply tendsto_nhds_unique (hN _)
      simp [r]

end Langlands.Analysis
