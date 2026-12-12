import Langlands.Analysis.HolomorphicSampleEndpointLimit
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform exponential-polynomial coefficient recovery at a real endpoint -/

noncomputable section

set_option autoImplicit false

open Filter Metric Polynomial Set
open scoped Topology

namespace Langlands.Analysis

private theorem eventually_polynomial_mul_decay (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, (1 + |t|) ^ d * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) (c / 2) (by positivity)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have h' := (h.const_mul (Real.exp (c / 2)))
  rw [mul_zero] at h'
  have he : ∀ᶠ t : ℝ in atTop, Real.exp (c / 2) *
      ((t + 1) ^ (d : ℝ) * Real.exp (-(c / 2) * (t + 1))) < 1 :=
    h'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  rw [Real.rpow_natCast, mul_left_comm, ← Real.exp_add, add_comm t 1,
    show c / 2 + -(c / 2) * (1 + t) = -(c / 2) * t by ring] at ht
  rw [abs_of_nonneg ht₀, show -c * t = -(c / 2) * t + -(c / 2) * t by ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ht.le

/-- Exact shifted samples recover the prescribed polynomial data uniformly at
the real endpoint, when the holomorphic samples have exponential growth
and their real restrictions have exponentially small remainders. -/
def HolomorphicRayCoefficientRecoveryStatement : Prop :=
  ∀ {A ι : Type*} [Fintype ι] (z : ι → ℂ) (d : ℕ),
    ∀ (F : ℝ → A → ℂ → ℂ) (p : A → ℝ → ι → ℂ[X]) (r C M c : ℝ),
      0 < r → 0 ≤ C → 0 ≤ M → 0 < c →
      (∀ a x i, (p a x i).natDegree ≤ d) →
      (∀ t a, DifferentiableOn ℂ (F t a) (ball 0 r)) →
      (∀ t a s, s ∈ ball (0 : ℂ) r → ‖F t a s‖ ≤ C * Real.exp (M * |t|)) →
      let R (t : ℝ) (a : A) (s : ℝ) :=
        F t a (s : ℂ) - ∑ i, (p a s i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))
      (∀ l u : ℝ, 0 < l → l ≤ u → u < r →
        ∃ (B T : ℝ), 0 ≤ B ∧ ∀ t ≥ T, ∀ a s, s ∈ Icc l u →
          ‖R t a s‖ ≤ B * Real.exp (-c * t)) →
      (∀ a, ∃ (B T : ℝ), 0 ≤ B ∧ ∀ t ≥ T, ‖R t a 0‖ ≤ B * Real.exp (-c * t)) →
      ∀ (extract : (ι → ℂ[X]) → ℂ) (S : Finset ℝ) (w : ℝ → S → ℂ) (D : ℝ), 0 ≤ D →
        (∀ t, ∑ u, ‖w t u‖ ≤ D * (1 + |t|) ^ d) →
        (∀ q : ι → ℂ[X], (∀ i, (q i).natDegree ≤ d) → ∀ t,
          (∑ u : S, w t u * (∑ a, (q a).eval ((t + u.val : ℝ) : ℂ) *
            Complex.exp (z a * ((t + u.val : ℝ) : ℂ)))) = extract q) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ a,
          ‖(∑ u : S, w t u * F (t + u.val) a 0) - extract (p a 0)‖ ≤
            B * Real.exp (-(c / 4) * t)

set_option maxHeartbeats 850000 in
theorem holomorphicRayCoefficientRecovery : HolomorphicRayCoefficientRecoveryStatement := by
  classical
  intro A ι _ z d F p r C M c hr hC hM hc hp hF hG R hR hR₀ extract S w D hD hw hrec
  let J : ℝ := ∑ u : S, |u.val|
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hJu (u : S) : |u.val| ≤ J :=
    Finset.single_le_sum (f := fun u : S => |u.val|) (fun u _ => abs_nonneg _) (Finset.mem_univ _)
  let G (t : ℝ) (a : A) (s : ℂ) := ∑ u : S, w t u * F (t + u.val) a s
  have hGone (t : ℝ) (a : A) : DifferentiableOn ℂ (G t a) (ball 0 r) := by
    exact DifferentiableOn.fun_sum fun u _ => (hF (t + u.val) a).const_mul _
  have hGbound (t : ℝ) (ht : 0 ≤ t) (a : A) (s : ℂ) (hs : s ∈ ball 0 r) :
      ‖G t a s‖ ≤ (D * C * Real.exp (M * J)) * Real.exp ((M + d) * t) := by
    calc
      _ ≤ ∑ u : S, ‖w t u‖ * ‖F (t + u.val) a s‖ := by
        simpa only [G, norm_mul] using norm_sum_le _ (fun u : S => w t u * F (t + u.val) a s)
      _ ≤ ∑ u : S, ‖w t u‖ * (C * Real.exp (M * (t + J))) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ((hG _ a s hs).trans ?_)
          (norm_nonneg _)
        have h := (abs_add_le t u.val).trans (add_le_add (abs_of_nonneg ht).le (hJu u))
        gcongr
      _ ≤ D * (1 + t) ^ d * (C * Real.exp (M * (t + J))) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by simpa only [abs_of_nonneg ht] using hw t) (by positivity)
      _ ≤ D * (Real.exp t) ^ d * (C * Real.exp (M * (t + J))) := by
        gcongr
        linarith [Real.add_one_le_exp t]
      _ = _ := by
        rw [← Real.exp_nat_mul, mul_add, add_mul, Real.exp_add, Real.exp_add]
        ring
  have herror (B T : ℝ) (hB : 0 ≤ B) (a : A) (s : ℝ)
      (he : ∀ u ≥ T, ‖R u a s‖ ≤ B * Real.exp (-c * u))
      (t : ℝ) (ht : T + J ≤ t)
      (htd : (1 + |t|) ^ d * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t)) :
      ‖G t a (s : ℂ) - extract (p a s)‖ ≤
        (D * B * Real.exp (c * J)) * Real.exp (-(c / 2) * t) := by
    rw [← hrec (p a s) (hp a s) t]
    have hG' : G t a (s : ℂ) - (∑ u : S, w t u * (∑ b, (p a s b).eval ((t + u.val : ℝ) : ℂ) *
        Complex.exp (z b * ((t + u.val : ℝ) : ℂ)))) =
        ∑ u : S, w t u * R (t + u.val) a s := by
      simp only [G, R, mul_sub, Finset.sum_sub_distrib]
    rw [hG']
    calc
      _ ≤ ∑ u : S, ‖w t u‖ * ‖R (t + u.val) a s‖ := by
        simpa only [norm_mul] using norm_sum_le _ (fun u : S => w t u * R (t + u.val) a s)
      _ ≤ ∑ u : S, ‖w t u‖ * (B * Real.exp (-c * (t - J))) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          ((he _ (by linarith [(abs_le.mp (hJu u)).1])).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by linarith [(abs_le.mp (hJu u)).1]) (neg_nonpos.mpr hc.le))) hB
      _ ≤ D * (1 + |t|) ^ d * (B * Real.exp (-c * (t - J))) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw t) (by positivity)
      _ = (D * B * Real.exp (c * J)) * ((1 + |t|) ^ d * Real.exp (-c * t)) := by
        rw [show -c * (t - J) = c * J + -c * t by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htd (by positivity)
  have hd := eventually_polynomial_mul_decay d hc
  have hpoint (a : A) : Tendsto (fun t => G t a 0) atTop (𝓝 (extract (p a 0))) := by
    obtain ⟨B, T, hB, hT⟩ := hR₀ a
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0)))
      |>.const_mul (D * B * Real.exp (c * J))
    rw [mul_zero] at h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_ge_atTop (T + J), hd] with t ht htd
    simpa only [Complex.ofReal_zero, Function.comp_apply, id_eq] using herror B T hB a 0 hT t ht htd
  have hinterior (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) (hu : u < r) :
      ∃ (B T : ℝ), 0 ≤ B ∧ 0 ≤ T ∧ ∀ t ≥ T, ∀ a x, x ∈ Icc l u →
        ‖G (t + 1) a (x : ℂ) - G t a (x : ℂ)‖ ≤ B * Real.exp (-(c / 2) * t) := by
    obtain ⟨B, T, hB, hT⟩ := hR l u hl hlu hu
    obtain ⟨E, hE⟩ := eventually_atTop.mp hd
    let M₀ := D * B * Real.exp (c * J)
    have hM₀ : 0 ≤ M₀ := by positivity
    refine ⟨2 * M₀, max 0 (max (T + J) E), by positivity, le_max_left _ _, ?_⟩
    intro t ht a x hx
    have hTt : T + J ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have hEt : E ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have h₁ := herror B T hB a x (fun u hu => hT u hu a x hx) t hTt (hE t hEt)
    have h₂ := herror B T hB a x (fun u hu => hT u hu a x hx) (t + 1) (by linarith)
      (hE (t + 1) (by linarith))
    have hExp : Real.exp (-(c / 2) * (t + 1)) ≤ Real.exp (-(c / 2) * t) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ ‖G (t + 1) a (x : ℂ) - extract (p a x)‖ +
          ‖G t a (x : ℂ) - extract (p a x)‖ := by
        simpa only [norm_sub_rev (extract (p a x)) (G t a (x : ℂ))] using
          norm_sub_le_norm_sub_add_norm_sub (G (t + 1) a (x : ℂ)) (extract (p a x)) (G t a (x : ℂ))
      _ ≤ M₀ * Real.exp (-(c / 2) * t) + M₀ * Real.exp (-(c / 2) * t) :=
        add_le_add (h₂.trans (mul_le_mul_of_nonneg_left hExp hM₀)) h₁
      _ = _ := by ring
  obtain ⟨B, hB, hLim⟩ := holomorphicSampleEndpointLimit G (fun a => extract (p a 0))
    r (D * C * Real.exp (M * J)) (M + d) (c / 2) hr (by positivity) (by positivity) (by positivity)
    (fun t _ a => hGone t a) hGbound hinterior hpoint
  refine ⟨B, hB, fun t ht a => ?_⟩
  simpa only [G, show c / 2 / 2 = c / 4 by ring] using hLim t ht a

end Langlands.Analysis
