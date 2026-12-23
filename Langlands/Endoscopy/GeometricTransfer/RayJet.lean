import Langlands.Endoscopy.SimultaneousTransfer.FiniteBlock
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Ring

/-! # Infinitesimal inversion on regular rays -/

noncomputable section
open Asymptotics Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RayJet
open SimultaneousTransfer

/-- Taylor coefficient at the endpoint of a regular ray, computed on a smooth extension. -/
def coeff (f : ℝ → ℂ) (n : ℕ) : ℂ := (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

variable {f : ℝ → ℂ}

theorem leading (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) (h : ∀ k < n, coeff f k = 0) :
    (fun t => f t - t ^ n • coeff f n) =o[𝓝[>] (0 : ℝ)] fun t => t ^ n := by
  obtain ⟨u, hu, hd⟩ := (contDiffAt_infty.mp hf n).contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hu
  have hm : (0 : ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) r) hm (hd.mono hs)
  rw [Metric.isOpen_ball.nhdsWithin_eq hm] at ht
  refine (ht.mono nhdsWithin_le_nhds).congr ?_ (fun t => by simp)
  intro t
  rw [taylor_within_apply, Finset.sum_range_succ, sub_zero]
  have eq (k : ℕ) :
      ((k.factorial : ℝ)⁻¹ * t ^ k) • iteratedDerivWithin k f (Metric.ball 0 r) 0 =
        t ^ k • coeff f k := by
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hm, mul_comm, mul_smul, coeff]
  simp_rw [eq]
  rw [Finset.sum_eq_zero (fun k hk => by rw [h k (Finset.mem_range.mp hk), smul_zero]), zero_add]

theorem vanishing_iff (hf : ContDiffAt ℝ ∞ f 0) :
    (∀ n, coeff f n = 0) ↔ ∀ n : ℕ, f =o[𝓝[>] (0 : ℝ)] fun t => t ^ n := by
  constructor
  · intro h n
    simpa only [h, smul_zero, sub_zero] using leading hf n (fun k _ => h k)
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht : (fun t : ℝ => t ^ n • coeff f n) =o[𝓝[>] (0 : ℝ)] fun t => t ^ n := by
      simpa only [sub_sub_cancel] using (h n).sub (leading hf n ih)
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    obtain ⟨t, hl, hpos⟩ := ((ht.bound (half_pos hp)).and
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
    rw [norm_smul, mul_comm] at hl
    exact (not_lt_of_ge hl) (mul_lt_mul_of_pos_right (half_lt_self hp)
      (norm_pos_iff.mpr (pow_ne_zero n hpos.ne')))

variable {I J : Type*} [Fintype J] {g : J → ℝ → ℂ}

/-- Flatness propagates through bounded linear combinations even when their coefficients
have no prescribed values or derivatives at the endpoint. -/
theorem recover (hf : ContDiffAt ℝ ∞ f 0) (hg : ∀ j, ContDiffAt ℝ ∞ (g j) 0)
    (a : J → ℝ → ℂ) (hb : ∀ j, a j =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = ∑ j, a j t * g j t)
    (h : ∀ j n, coeff (g j) n = 0) : ∀ n, coeff f n = 0 := by
  apply (vanishing_iff hf).mpr
  intro n
  have hj (j : J) : (fun t => a j t * g j t) =o[𝓝[>] (0 : ℝ)] fun t => t ^ n := by
    simpa only [one_mul] using (hb j).mul_isLittleO ((vanishing_iff (hg j)).mp (h j) n)
  refine (IsLittleO.sum (s := Finset.univ) (fun j _ => hj j)).congr' ?_ .rfl
  filter_upwards [he] with t ht
  rw [Finset.sum_apply, ht]

variable [Fintype I]

/-- Constant component index, fixed row normalization in absolute value and phase
transfer factors suffice for bounded inversion along the ray. -/
theorem bounded (B : ℝ → FiniteBlock I J) (i : I) (j : J) (m : ℕ) (r : ℝ)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), (B t).index i = m ∧ ‖(B t).root j‖ = r ∧
      ‖(B t).delta j i‖ = 1) :
    (fun t => (B t).inverseCoeff i j) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
  refine isBigO_iff.mpr ⟨‖(m : ℂ)‖ * ‖(Fintype.card I : ℂ)‖⁻¹ * r⁻¹, ?_⟩
  filter_upwards [h] with t ht
  simp only [FiniteBlock.inverseCoeff, norm_mul, norm_inv, ht.1, ht.2.1, ht.2.2, norm_one,
    inv_one, mul_one, le_refl]

/-- A regular matching matrix on a punctured interval. Its inverse only needs
bounded rows in the direction being recovered. -/
theorem recover_block (i : I) (x : I → ℝ → ℂ) (hx : ContDiffAt ℝ ∞ (x i) 0)
    (hg : ∀ j, ContDiffAt ℝ ∞ (g j) 0) (B : ℝ → FiniteBlock I J)
    (hb : ∀ j, (fun t => (B t).inverseCoeff i j) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (B t).forward (fun k => x k t) = fun j => g j t)
    (h : ∀ j n, coeff (g j) n = 0) : ∀ n, coeff (x i) n = 0 := by
  refine recover hx hg _ hb ?_ h
  filter_upwards [he] with t ht
  have eq := (B t).left (fun k => x k t)
  rw [ht] at eq
  exact congrFun eq.symm i

end Langlands.Endoscopy.GeometricTransfer.RayJet
