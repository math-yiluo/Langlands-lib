import Langlands.AbelianScheme.ThetaFunctions.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # A nonzero theta function

For a `ThetaForm H` on a discrete lattice `Λ ⊆ ℂ^d`, the series
`θ₀(z) = ∑_{l ∈ Λ} exp (-π H(z, l) - π/2 H(l, l))` converges and defines a theta function of
`H`. Its value at `0` is the positive real number `∑_{l ∈ Λ} exp (-π/2 H(l, l))`, so it is not
zero. Products `θ₀(z - a) θ₀(z - b) θ₀(z + a + b)` are theta functions of `3 H`, and for every
point some such product does not vanish there. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex Filter Metric
open scoped Real Topology

/-- Gaussian decay beats exponential growth on a discrete lattice:
`∑_{l ∈ Λ} exp (B ‖l‖ - c ‖l‖²)` converges for `c > 0`. -/
theorem summable_exp_mul_norm_sub_sq {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) [DiscreteTopology Λ]
    (B : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun l : Λ => Real.exp (B * ‖(l : Fin d → ℂ)‖ - c * ‖(l : Fin d → ℂ)‖ ^ 2) := by
  set n := Module.finrank ℤ Λ + 1 with hn
  have hs := ZLattice.summable_norm_pow_inv Λ n (Nat.lt_succ_self _)
  set K := (n.factorial : ℝ) * Real.exp ((B + 1) ^ 2 / (4 * c)) with hK
  refine Summable.of_norm_bounded_eventually (hs.mul_left K) ?_
  filter_upwards [eventually_cofinite_ne (0 : Λ)] with l hl
  have ht : 0 < ‖(l : Fin d → ℂ)‖ := by
    rw [norm_pos_iff]
    simpa using hl
  set t := ‖(l : Fin d → ℂ)‖ with htdef
  have hlt : ‖l‖ = t := rfl
  rw [hlt, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), inv_pow]
  have hpow : t ^ n ≤ n.factorial * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht.le n
    rw [div_le_iff₀ (Nat.cast_pos.2 n.factorial_pos)] at this
    linarith
  have hq : (B + 1) * t - c * t ^ 2 ≤ (B + 1) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * c * t - (B + 1))]
  have htn : 0 < t ^ n := pow_pos ht n
  rw [← div_eq_mul_inv, le_div_iff₀ htn]
  calc Real.exp (B * t - c * t ^ 2) * t ^ n
      ≤ Real.exp (B * t - c * t ^ 2) * (n.factorial * Real.exp t) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = n.factorial * Real.exp ((B + 1) * t - c * t ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ K := by
        rw [hK]
        gcongr

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} (H : ThetaForm Λ)

/-- The terms `exp (-π H(z, l) - π/2 H(l, l))` of the basic theta series. -/
def seriesTerm (z : Fin d → ℂ) (l : Λ) : ℂ := cexp (-(π * H z l) - π / 2 * H l l)

/-- The basic theta series `θ₀(z) = ∑_{l ∈ Λ} exp (-π H(z, l) - π/2 H(l, l))`. -/
def theta0 (z : Fin d → ℂ) : ℂ := ∑' l : Λ, H.seriesTerm z l

theorem norm_seriesTerm (z : Fin d → ℂ) (l : Λ) :
    ‖H.seriesTerm z l‖ = Real.exp (-(π * (H z l).re) - π / 2 * (H l l).re) := by
  rw [seriesTerm, Complex.norm_exp]
  congr 1
  simp [sub_re, neg_re, mul_re]

theorem norm_seriesTerm_le {C c : ℝ} (hC : ∀ x y : Fin d → ℂ, ‖H x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hc : ∀ x : Fin d → ℂ, c * ‖x‖ ^ 2 ≤ (H x x).re) (z : Fin d → ℂ) (l : Λ) :
    ‖H.seriesTerm z l‖ ≤
      Real.exp (π * C * ‖z‖ * ‖(l : Fin d → ℂ)‖ - π / 2 * c * ‖(l : Fin d → ℂ)‖ ^ 2) := by
  rw [norm_seriesTerm]
  apply Real.exp_le_exp.2
  have h1 : -(H z l).re ≤ C * ‖z‖ * ‖(l : Fin d → ℂ)‖ :=
    ((neg_le_abs _).trans (abs_re_le_norm _)).trans (hC z l)
  have h2 := hc l
  nlinarith [Real.pi_pos]

theorem hasFDerivAt_seriesTerm (z : Fin d → ℂ) (l : Λ) :
    HasFDerivAt (fun z => H.seriesTerm z l) (H.seriesTerm z l • -((π : ℂ) • H.left l)) z := by
  have h := ((((H.left l).hasFDerivAt (x := z)).const_mul (π : ℂ)).neg.sub_const
    ((π : ℂ) / 2 * H l l)).cexp
  exact h

theorem summable_seriesTerm [DiscreteTopology Λ] (z : Fin d → ℂ) :
    Summable (H.seriesTerm z) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_bound
  obtain ⟨c, hc0, hc⟩ := H.exists_pos
  refine Summable.of_norm_bounded (summable_exp_mul_norm_sub_sq Λ (π * C * ‖z‖)
    (c := π / 2 * c) (by positivity)) fun l => ?_
  have := H.norm_seriesTerm_le hC hc z l
  convert this using 2

theorem hasFDerivAt_theta0 [DiscreteTopology Λ] (z₀ : Fin d → ℂ) :
    HasFDerivAt H.theta0 (∑' l : Λ, H.seriesTerm z₀ l • -((π : ℂ) • H.left l)) z₀ := by
  obtain ⟨C, hC0, hC⟩ := H.exists_bound
  obtain ⟨c, hc0, hc⟩ := H.exists_pos
  set R := ‖z₀‖ + 1
  have hsum := (summable_exp_mul_norm_sub_sq Λ (π * C * R + 1) (c := π / 2 * c)
    (by positivity)).mul_left (π * C)
  refine hasFDerivAt_tsum_of_isPreconnected hsum isOpen_ball (convex_ball z₀ 1).isPreconnected
    (fun l z _ => H.hasFDerivAt_seriesTerm z l) (fun l z hz => ?_) (mem_ball_self one_pos)
    (H.summable_seriesTerm z₀) (mem_ball_self one_pos)
  have hzR : ‖z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' z z₀
    rw [mem_ball, dist_eq_norm] at hz
    simp only [R]
    linarith [norm_sub_rev z z₀]
  have hleft : ‖H.left l‖ ≤ C * ‖(l : Fin d → ℂ)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [left_apply]
    calc ‖H x l‖ ≤ C * ‖x‖ * ‖(l : Fin d → ℂ)‖ := hC x l
      _ = C * ‖(l : Fin d → ℂ)‖ * ‖x‖ := by ring
  set t := ‖(l : Fin d → ℂ)‖
  have hterm : ‖H.seriesTerm z l‖ ≤ Real.exp (π * C * R * t - π / 2 * c * t ^ 2) := by
    refine (H.norm_seriesTerm_le hC hc z l).trans (Real.exp_le_exp.2 ?_)
    have : π * C * ‖z‖ * t ≤ π * C * R * t := by gcongr
    linarith
  have ht : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  rw [norm_smul, norm_neg, norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖H.seriesTerm z l‖ * (π * ‖H.left l‖)
      ≤ Real.exp (π * C * R * t - π / 2 * c * t ^ 2) * (π * (C * t)) := by
        gcongr
    _ = π * C * (t * Real.exp (π * C * R * t - π / 2 * c * t ^ 2)) := by ring
    _ ≤ π * C * (Real.exp t * Real.exp (π * C * R * t - π / 2 * c * t ^ 2)) := by
        gcongr
    _ = π * C * Real.exp ((π * C * R + 1) * t - π / 2 * c * t ^ 2) := by
        rw [← Real.exp_add]
        ring_nf

theorem differentiable_theta0 [DiscreteTopology Λ] : Differentiable ℂ H.theta0 :=
  fun z => (H.hasFDerivAt_theta0 z).differentiableAt

/-- The terms of the series are permuted by translation by a lattice vector, up to the factor
of automorphy; the leftover phase `exp (iπ Im H(l, μ))` is `1` because `Im H` is even. -/
theorem seriesTerm_add (z : Fin d → ℂ) (l μ : Λ) :
    H.seriesTerm (z + μ) (l - μ) = H.factor μ z * H.seriesTerm z l := by
  obtain ⟨k, hk⟩ := H.even_im l.2 μ.2
  have hsw := H.sub_swap l μ
  rw [hk] at hsw
  rw [seriesTerm, seriesTerm, factor, ← Complex.exp_add]
  have key : -(π * H (z + μ) ((l - μ : Λ) : Fin d → ℂ)) -
      π / 2 * H ((l - μ : Λ) : Fin d → ℂ) ((l - μ : Λ) : Fin d → ℂ) =
      (π * H z μ + π / 2 * H μ μ + (-(π * H z l) - π / 2 * H l l)) + k * (2 * π * I) := by
    simp only [Submodule.coe_sub, H.map_add_left, H.map_sub_left, H.map_sub_right]
    push_cast at hsw
    linear_combination (π / 2 : ℂ) * hsw
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem theta0_add [DiscreteTopology Λ] (z : Fin d → ℂ) {μ : Fin d → ℂ} (hμ : μ ∈ Λ) :
    H.theta0 (z + μ) = H.factor μ z * H.theta0 z := by
  rw [theta0, theta0, ← (Equiv.subRight (⟨μ, hμ⟩ : Λ)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext l
  exact H.seriesTerm_add z l ⟨μ, hμ⟩

theorem theta0_mem [DiscreteTopology Λ] : H.theta0 ∈ H.thetaSpace :=
  ⟨H.differentiable_theta0, fun _ hu z => H.theta0_add z hu⟩

/-- `θ₀(0) = ∑_{l ∈ Λ} exp (-π/2 H(l, l))` is a positive real number. -/
theorem theta0_zero_ne_zero [DiscreteTopology Λ] : H.theta0 0 ≠ 0 := by
  have hterm : ∀ l : Λ, H.seriesTerm 0 l =
      ((Real.exp (-(π / 2 * (H l l).re)) : ℝ) : ℂ) := by
    intro l
    rw [seriesTerm, H.map_zero_left, mul_zero, neg_zero, zero_sub]
    conv_lhs => rw [H.self_eq_re l]
    rw [ofReal_exp]
    push_cast
    ring_nf
  have hs : Summable fun l : Λ => Real.exp (-(π / 2 * (H l l).re)) := by
    have := (H.summable_seriesTerm 0).norm
    convert this using 1
    funext l
    rw [hterm, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [theta0, tsum_congr hterm, ← ofReal_tsum, ofReal_ne_zero]
  exact (hs.tsum_pos (fun l => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

theorem exists_mem_ne_zero [DiscreteTopology Λ] : ∃ f ∈ H.thetaSpace, f ≠ 0 :=
  ⟨H.theta0, H.theta0_mem, fun h => H.theta0_zero_ne_zero (by rw [h]; rfl)⟩

/-- For a nonzero theta function `f` and every point `z₀` some product
`f (z₀ - a) f (z₀ - b) f (z₀ + a + b)` is nonzero. -/
theorem exists_tripleProduct_ne_zero {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace)
    (hf0 : f ≠ 0) (z₀ : Fin d → ℂ) :
    ∃ a b : Fin d → ℂ, f (z₀ - a) * f (z₀ - b) * f (z₀ + a + b) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
  set a := z₀ - x
  have hd := hf.1
  have h1 : Differentiable ℂ fun b => f (z₀ - b) := hd.comp (differentiable_const _ |>.sub
    differentiable_id)
  have h2 : Differentiable ℂ fun b => f (z₀ + a + b) := hd.comp (differentiable_id.const_add _)
  have h10 : (fun b => f (z₀ - b)) ≠ 0 := fun h => hx (by
    simpa [a] using congrFun h a)
  have h20 : (fun b => f (z₀ + a + b)) ≠ 0 := fun h => hx (by
    have := congrFun h (x - z₀ - a)
    simpa using this)
  obtain ⟨b, hb1, hb2⟩ := ((Langlands.Analysis.SeveralComplex.dense_ne_zero h1 h10).inter_of_isOpen_left
    (Langlands.Analysis.SeveralComplex.dense_ne_zero h2 h20)
    (isOpen_ne_fun h1.continuous continuous_const)).nonempty
  refine ⟨a, b, mul_ne_zero (mul_ne_zero ?_ hb1) hb2⟩
  simpa [a] using hx

/-- The theta functions of `3 H` have no common zero. -/
theorem exists_mem_scale_three_ne_zero [DiscreteTopology Λ] (z₀ : Fin d → ℂ) :
    ∃ φ ∈ (H.scale 3 three_ne_zero).thetaSpace, φ z₀ ≠ 0 := by
  obtain ⟨f, hf, hf0⟩ := H.exists_mem_ne_zero
  obtain ⟨a, b, hab⟩ := H.exists_tripleProduct_ne_zero hf hf0 z₀
  exact ⟨_, H.tripleProduct_mem hf a b, hab⟩

end ThetaForm

end Langlands.AbelianScheme
