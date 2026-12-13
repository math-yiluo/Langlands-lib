import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # Removing inverse powers by successive dilations -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis

open Filter
open scoped Topology

/-- The order `n` dilation difference preserves constants and eliminates the
first `n` inverse powers. -/
def dilationDifference : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f => f
  | n+1, f => fun t =>
      (2 ^ (n + 1) * dilationDifference n f t - dilationDifference n f (t / 2)) /
        (2 ^ (n + 1) - 1)

namespace dilationDifference

private theorem half_tendsto : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [id_eq, zero_div] using
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := (0 : ℝ))
        |>.div_const (2 : ℝ)) (s := Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (show 0 < t from ht)

theorem tendsto {f : ℝ → ℂ} {a : ℂ} (n : ℕ) (h : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (dilationDifference n f) (𝓝[>] 0) (𝓝 a) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hp : (1 : ℝ) < 2 ^ (n+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    have hn : (2 : ℂ) ^ (n+1) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
    have he : ((2 : ℂ) ^ (n+1) * a - a) / (2 ^ (n+1) - 1) = a := by
      rw [← sub_one_mul, mul_div_cancel_left₀ a hn]
    have hlim := ((ih.const_mul ((2 : ℂ) ^ (n+1))).sub (ih.comp half_tendsto)).div_const
      ((2 : ℂ) ^ (n+1) - 1)
    rw [he] at hlim
    exact hlim

theorem congr {f g : ℝ → ℂ} {t : ℝ} (n : ℕ) (ht : 0 < t)
    (h : ∀ s : ℝ, 0 < s → f s = g s) : dilationDifference n f t = dilationDifference n g t := by
  induction n generalizing t with
  | zero => exact h _ ht
  | succ n ih => simp only [dilationDifference, ih ht, ih (half_pos ht)]

theorem sub (n : ℕ) (f g : ℝ → ℂ) :
    dilationDifference n (f - g) = dilationDifference n f - dilationDifference n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [Pi.sub_apply, dilationDifference, ih]
    ring

theorem const_mul (n : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    dilationDifference n (fun t => c * f t) = fun t => c * dilationDifference n f t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [dilationDifference, ih]
    ring

theorem sum {ι : Type*} (n : ℕ) (S : Finset ι) (f : ι → ℝ → ℂ) :
    dilationDifference n (fun t => ∑ i ∈ S, f i t) = fun t => ∑ i ∈ S, dilationDifference n (f i) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [dilationDifference, ih, Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]

private theorem scale_half (n : ℕ) {c : ℂ} {f : ℝ → ℂ} (h : ∀ t, f (t / 2) = c * f t) :
    ∀ t, dilationDifference n f (t / 2) = c * dilationDifference n f t := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro t
    simp only [dilationDifference, ih]
    ring

theorem inv_pow (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    dilationDifference n (fun t => (t : ℂ)⁻¹ ^ k) = 0 := by
  have h (t : ℝ) : ((↑(t / 2) : ℂ)⁻¹ ^ k) = 2 ^ k * (t : ℂ)⁻¹ ^ k := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, inv_div, div_eq_mul_inv, mul_pow]
  induction n with
  | zero => omega
  | succ n ih =>
    funext t
    rcases hkn.eq_or_lt with rfl | hlt
    · have h' := scale_half n (f := fun t => (t : ℂ)⁻¹ ^ (n + 1)) h t
      simp only [dilationDifference, h', sub_self, zero_div, Pi.zero_apply]
    · simp only [dilationDifference, ih (Nat.le_of_lt_succ hlt), Pi.zero_apply,
        mul_zero, sub_self, zero_div]

end dilationDifference

open MeasureTheory
open scoped ContDiff

universe u

/-- Uniform oscillatory estimate on an open conical set preserved by separate
positive dilations of the two eigenspaces of a compatible involution. -/
def QuadraticDilationEstimateStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : LinearMap.BilinForm ℝ E), B.IsSymm →
  ∀ J : E →ₗ[ℝ] E, (∀ x, J (J x) = x) → (∀ x y, B (J x) y = B x (J y)) →
    (∀ x, x ≠ 0 → 0 < B (J x) x) →
  ∀ S : Set E, IsOpen S → (∀ᵐ x ∂μ, x ∈ S) →
    (∀ x ∈ S, ∀ u v : ℝ, 0 < u → 0 < v → u • (x + J x) + v • (x - J x) ∈ S) →
  ∀ (n : ℕ) (R : ℝ), 0 < R → ∃ (N : ℕ) (C : ℝ), 0 < C ∧
  ∀ a : E → ℂ, (∀ x, R ≤ ‖x‖ → a x = 0) → ContDiffOn ℝ ∞ a S →
  ∀ ε : ℝ, 0 ≤ ε → (∀ j ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ j a x‖ ≤ ε) →
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖dilationDifference n (fun s => (s : ℂ)⁻¹ ^ n *
      ∫ x, Complex.exp (Complex.I * (B x x : ℂ)) * a (s • x) ∂μ) t‖ ≤ C * ε

end Langlands.Analysis
