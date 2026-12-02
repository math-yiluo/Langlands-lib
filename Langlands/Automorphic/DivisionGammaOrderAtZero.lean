import Langlands.Automorphic.DivisionMemberGammaFactor

/-! # Orders of rational functions at zero and the real spectral parameter -/

noncomputable section

open Filter Topology Polynomial

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.RankinSelberg

/-- A nonzero complex polynomial is `X ^ natTrailingDegree` times a polynomial that does not
vanish at `0`. -/
theorem exists_eq_X_pow_natTrailingDegree_mul {p : ℂ[X]} (hp : p ≠ 0) :
    ∃ p' : ℂ[X], p = X ^ p.natTrailingDegree * p' ∧ p'.eval 0 ≠ 0 := by
  obtain ⟨p', h, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨p', ?_, fun h0 => hnd (dvd_iff_isRoot.2 h0)⟩
  simpa [rootMultiplicity_eq_natTrailingDegree'] using h

/-- Near `0`, a nonzero rational function `R` is `x ^ orderAtZero R` times a function that is
continuous and nonzero at `0`. -/
theorem exists_eval_eq_zpow_orderAtZero_mul {R : RatFunc ℂ} (hR : R ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g 0 ≠ 0 ∧
      ∀ x : ℂ, x ≠ 0 → R.eval (RingHom.id ℂ) x = x ^ orderAtZero R * g x := by
  obtain ⟨a, ha, ha0⟩ := exists_eq_X_pow_natTrailingDegree_mul (RatFunc.num_ne_zero hR)
  obtain ⟨b, hb, hb0⟩ := exists_eq_X_pow_natTrailingDegree_mul R.denom_ne_zero
  refine ⟨fun x => a.eval x / b.eval x, ?_, div_ne_zero ha0 hb0, fun x hx => ?_⟩
  · exact a.continuous.continuousAt.div b.continuous.continuousAt hb0
  have e1 : R.num.eval x = x ^ R.num.natTrailingDegree * a.eval x := by
    calc R.num.eval x = (X ^ R.num.natTrailingDegree * a).eval x := congrArg (eval x) ha
      _ = _ := by simp
  have e2 : R.denom.eval x = x ^ R.denom.natTrailingDegree * b.eval x := by
    calc R.denom.eval x = (X ^ R.denom.natTrailingDegree * b).eval x := congrArg (eval x) hb
      _ = _ := by simp
  rw [RatFunc.eval, eval₂_id, eval₂_id, e1, e2, orderAtZero, zpow_sub₀ hx, zpow_natCast,
    zpow_natCast, mul_div_mul_comm]

/-- The spectral point `q^(-t)` tends to `0` as the real parameter `t` tends to `∞`. -/
theorem tendsto_spectralPoint_atTop {q : ℕ} (hq : 1 < q) :
    Tendsto (fun t : ℝ => spectralPoint q (t : ℂ)) atTop (𝓝 0) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h : Tendsto (fun t : ℝ => (q : ℝ) ^ (-t)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ hq').comp tendsto_neg_atTop_atBot
  have h' := (Complex.continuous_ofReal.tendsto 0).comp h
  simp only [Complex.ofReal_zero] at h'
  refine h'.congr fun t => ?_
  simp [Function.comp, spectralPoint_ofReal]

end Langlands.Automorphic.DivisionHeckeClass
