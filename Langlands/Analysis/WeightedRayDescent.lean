import Langlands.Analysis.FiniteDimensionalSampleBound
import Mathlib.Analysis.Complex.Exponential

/-! # Polynomial weights in a descent along finitely many rays -/

noncomputable section
set_option autoImplicit false
open Filter Topology
namespace Langlands.Analysis

variable {X I E : Type*} [Monoid E]

/-- Points of large height occur as endpoints of segments in finitely many
directions. On each segment the scale factors exactly and the model error is
bounded. Earlier samples lie at strictly lower but comparable heights. -/
def HasRayDescent (p : X → E) (h s : X → ℝ) (f : E → ℂ) (t : I → E)
    (q : I → ℕ → ℝ) (g : I → E → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ D : ℝ, 0 ≤ D ∧ ∀ x, D ≤ h x →
    ∃ (i : I) (z : E) (b : ℝ), 0 < b ∧ p x = t i ^ n * z ∧ s x = b * q i n ∧
      ‖f (p x) - g i (p x)‖ ≤ D ∧
      ∀ k < n, ∃ y, h y + 1 ≤ h x ∧ h x ≤ h y + D ∧ p y = t i ^ k * z ∧
        s y = b * q i k ∧ ‖f (p y) - g i (p y)‖ ≤ D

private theorem exists_power_threshold (D : ℝ) (d : ℕ) :
    ∃ R : ℝ, D ≤ R ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → R ≤ x → x ≤ y + D →
      (1 + x) ^ d ≤ 2 * (1 + y) ^ d := by
  have hlim : Tendsto (fun y : ℝ => (1 + D / (1 + y)) ^ d) atTop (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ => 1 + y) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := D)).div_atTop ht)).pow d
  obtain ⟨u,hu⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨max D (u + D),le_max_left _ _,fun x y hx hy hx' hxy => ?_⟩
  have hh : (1 + D / (1 + y)) ^ d < 2 := hu y (by linarith [le_max_right D (u + D)])
  have hp : 0 < 1 + y := by positivity
  rw [← div_le_iff₀ (pow_pos hp d), ← div_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ d) hh.le
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

private theorem scale_sample {b q : ℝ} (hb : 0 < b) (hq : 0 < q) (w : ℝ) (u : ℂ) :
    w / b * ‖u / (q : ℂ)‖ = w / (b * q) * ‖u‖ := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hq.le]
  field_simp

/-- If the normalizer dominates a polynomial weight, the same holds after
multiplication by the original function, assuming ray descent, boundedness on
bounded heights, and contraction of the normalized models. -/
theorem HasRayDescent.exists_bound [Finite I] {p : X → E} {h s : X → ℝ} {f : E → ℂ}
    {t : I → E} {q : I → ℕ → ℝ} {g : I → E → ℂ}
    (ha : HasRayDescent p h s f t q g) (hh : ∀ x, 0 ≤ h x) (hs : ∀ x, 0 < s x)
    (hq : ∀ i n, 0 < q i n) (hf : ∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, h x ≤ R → ‖f (p x)‖ ≤ B)
    (hg : ∀ i, HasSampleContraction (fun n z => g i (t i ^ n * z) / (q i n : ℂ)))
    (d : ℕ) (hd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, (1 + h x) ^ d ≤ B * s x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f (p x)‖ * (1 + h x) ^ d ≤ B * s x := by
  obtain ⟨A,hA,hA'⟩ := hd
  let w (x : X) := (1 + h x) ^ d / s x
  have hw (x) : 0 ≤ w x := div_nonneg (pow_nonneg (by linarith [hh x]) _) (hs x).le
  have hw' (x) : w x ≤ A := (div_le_iff₀ (hs x)).mpr (hA' x)
  suffices ∃ B : ℝ, 0 ≤ B ∧ ∀ x, w x * ‖f (p x)‖ ≤ B by
    obtain ⟨B,hB,hB'⟩ := this
    refine ⟨B,hB,fun x => (div_le_iff₀ (hs x)).mp ?_⟩
    rw [mul_comm, mul_div_right_comm]
    exact hB' x
  apply exists_bound_of_sample_contraction hg h _ hh
  intro n hn
  obtain ⟨D,hD,hstep⟩ := ha n hn
  obtain ⟨R,hR,hpow⟩ := exists_power_threshold D d
  obtain ⟨B,hB,hB'⟩ := hf R
  refine ⟨max (A * B) (2 * (A * D)),by positivity,fun x => ?_⟩
  rcases le_total (h x) R with hx | hx
  · exact Or.inl ((mul_le_mul (hw' x) (hB' x hx) (norm_nonneg _) hA).trans (le_max_left _ _))
  obtain ⟨i,z,b,hb,hx',hsx,he,hl⟩ := hstep x (hR.trans hx)
  have herr (y) (he' : ‖f (p y) - g i (p y)‖ ≤ D) :
      w y * ‖f (p y) - g i (p y)‖ ≤ A * D := mul_le_mul (hw' y) he' (norm_nonneg _) hA
  have hC := le_max_right (A * B) (2 * (A * D))
  have hAD : 0 ≤ A * D := by positivity
  refine Or.inr ⟨i,z,(1 + h x) ^ d / b,div_nonneg (pow_nonneg (by linarith [hh x]) _) hb.le,?_,?_⟩
  · rw [scale_sample hb (hq i n),← hsx,← hx']
    change w x * _ ≤ _ + w x * _
    have ht' := norm_add_le (f (p x) - g i (p x)) (g i (p x))
    rw [sub_add_cancel] at ht'
    linarith [herr x he,mul_le_mul_of_nonneg_left ht' (hw x)]
  · intro k hk
    obtain ⟨y,hy,hy',hpy,hsy,he'⟩ := hl k hk
    refine ⟨y,hy,?_⟩
    rw [scale_sample hb (hq i k),← hsy,← hpy]
    have hwy : (1 + h x) ^ d / s y ≤ 2 * w y := by
      unfold w
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hpow _ _ (hh x) (hh y) hx hy') (hs y).le
    refine le_trans (mul_le_mul_of_nonneg_right hwy (norm_nonneg _)) ?_
    have ht := norm_sub_le (f (p y)) (f (p y) - g i (p y))
    rw [sub_sub_cancel] at ht
    linarith [herr y he',mul_le_mul_of_nonneg_left ht (hw y)]

/-- An exponential lower bound for the normalizer handles every polynomial
weight in the height. -/
theorem HasRayDescent.exists_bound_of_exp [Finite I] {p : X → E} {h s : X → ℝ} {f : E → ℂ}
    {t : I → E} {q : I → ℕ → ℝ} {g : I → E → ℂ}
    (ha : HasRayDescent p h s f t q g) (hh : ∀ x, 0 ≤ h x) (hs : ∀ x, Real.exp (h x) ≤ s x)
    (hq : ∀ i n, 0 < q i n) (hf : ∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, h x ≤ R → ‖f (p x)‖ ≤ B)
    (hg : ∀ i, HasSampleContraction (fun n z => g i (t i ^ n * z) / (q i n : ℂ))) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f (p x)‖ * (1 + h x) ^ d ≤ B * s x := by
  refine ha.exists_bound hh (fun x => (Real.exp_pos _).trans_le (hs x)) hq hf hg d
    ⟨Real.exp 1 * d.factorial,by positivity,fun x => ?_⟩
  have hfac : 0 < (d.factorial : ℝ) := by positivity
  have hu := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (1 + h x) (add_nonneg zero_le_one (hh x)) d)
  rw [Real.exp_add,mul_right_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (hs x) (by positivity))

end Langlands.Analysis
