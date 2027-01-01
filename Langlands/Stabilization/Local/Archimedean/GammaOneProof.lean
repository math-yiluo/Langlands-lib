import Langlands.Stabilization.Local.Archimedean.GammaOne
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The regular value and residues of `Γ₁`

We work with the entire reciprocal Gamma function. Its functional equation shows that
its zeros at the nonpositive integers are simple, so its logarithmic derivative has
residue one there. This gives the local limits for each of the four digamma terms. -/

noncomputable section

open Complex Filter Topology

namespace Langlands.Stabilization.Local.Archimedean

private theorem digamma_eq_neg_logDeriv :
    digamma = fun z => -logDeriv (fun s : ℂ => (Gamma s)⁻¹) z := by
  funext z
  simpa [digamma_def] using logDeriv_fun_zpow (differentiable_one_div_Gamma z) (-1)

private theorem analyticAt_digamma {w : ℂ} (hw : ∀ m : ℕ, w ≠ -m) :
    AnalyticAt ℂ digamma w := by
  have hg : AnalyticAt ℂ (fun s => (Gamma s)⁻¹) w := differentiable_one_div_Gamma.analyticAt w
  rw [digamma_eq_neg_logDeriv]
  exact (hg.deriv.div hg (inv_ne_zero (Gamma_ne_zero hw))).neg

private theorem not_pole_of_two_mul {w : ℂ} {j : ℤ} (hj : 2 * w = j)
    (hj' : ∀ m : ℕ, j ≠ -2 * m) : ∀ m : ℕ, w ≠ -m := by
  intro m h
  apply hj' m
  have : ((j : ℤ) : ℂ) = ((-2 * m : ℤ) : ℂ) := by
    rw [← hj, h]
    push_cast
    ring
  exact_mod_cast this

/-- Differentiating `G(z) = z G(z+1)` gives `G′(0) = 1` and
`G′(-n-1) = (-n-1) G′(-n)` for `G = 1/Γ`. -/
private theorem deriv_invGamma_ne_zero (n : ℕ) :
    deriv (fun s : ℂ => (Gamma s)⁻¹) (-(n : ℂ)) ≠ 0 := by
  let G := fun s : ℂ => (Gamma s)⁻¹
  have hG : Differentiable ℂ G := differentiable_one_div_Gamma
  have hrec (z : ℂ) : deriv G z = G (z + 1) + z * deriv G (z + 1) := by
    have h := (hasDerivAt_id' z).mul
      (((hG (z + 1)).hasDerivAt).comp z ((hasDerivAt_id' z).add_const 1))
    have he : (fun x : ℂ => x) * (G ∘ fun x => x + 1) = G :=
      (funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one).symm
    simpa only [he, Function.comp_apply, one_mul, mul_one] using h.deriv
  change deriv G (-(n : ℂ)) ≠ 0
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero, hrec]
    simp [G, Gamma_one]
  | succ n ih =>
    rw [hrec, show -((n.succ : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring,
      show G (-(n : ℂ)) = 0 by simp [G, Gamma_neg_nat_eq_zero], zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)) ih

private theorem residue_digamma (n : ℕ) :
    Tendsto (fun z => (z + n) * digamma z) (𝓝[≠] (-(n : ℂ))) (𝓝 (-1)) := by
  have hg := differentiable_one_div_Gamma.analyticAt (-(n : ℂ))
  have h := hg.tendsto_mul_logDeriv_simple_zero (by simp [Gamma_neg_nat_eq_zero])
    (deriv_invGamma_ne_zero n)
  simpa only [digamma_eq_neg_logDeriv, sub_neg_eq_add, mul_neg] using h.neg

private theorem residue_comp (n : ℕ) {c d k : ℂ} (hc : c ≠ 0) (hk : c * k + d = -n) :
    Tendsto (fun s => (s - k) * digamma (c * s + d)) (𝓝[≠] k) (𝓝 (-c⁻¹)) := by
  have hmap : Tendsto (fun s => c * s + d) (𝓝[≠] k) (𝓝[≠] (-(n : ℂ))) := by
    have hd := ((hasDerivAt_id' k).const_mul c).add_const d
    simpa only [hk] using hd.tendsto_nhdsNE (by simpa using hc)
  have h' := ((residue_digamma n).comp hmap).const_mul c⁻¹
  rw [show -c⁻¹ = c⁻¹ * -1 by ring]
  refine h'.congr fun s => ?_
  simp only [Function.comp]
  rw [show c * s + d + n = c * (s - k) by linear_combination hk, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

private theorem regular_comp {c d k : ℂ} (hw : ∀ m : ℕ, c * k + d ≠ -m) :
    Tendsto (fun s => (s - k) * digamma (c * s + d)) (𝓝[≠] k) (𝓝 0) := by
  have hc : ContinuousAt (fun s => digamma (c * s + d)) k :=
    (analyticAt_digamma hw).continuousAt.comp (f := fun s => c * s + d) (by fun_prop)
  have h := ((continuous_sub_right k).continuousAt.mul hc).tendsto
  simpa using! h.mono_left (nhdsWithin_le_nhds (s := {k}ᶜ))

private theorem gammaOne_affine (s : ℂ) :
    gammaOne s = (digamma (2⁻¹ * s + 0) + digamma ((-2⁻¹) * s + 0) -
      digamma (2⁻¹ * s + 2⁻¹) - digamma ((-2⁻¹) * s + 2⁻¹)) / 4 := by
  unfold gammaOne
  rw [show s / 2 = 2⁻¹ * s + 0 by ring, show -s / 2 = (-2⁻¹) * s + 0 by ring,
    show (1 + s) / 2 = 2⁻¹ * s + 2⁻¹ by ring, show (1 - s) / 2 = (-2⁻¹) * s + 2⁻¹ by ring]

private theorem residue_expand (k : ℂ) :
    (fun s : ℂ => (s - k) * gammaOne s) = fun s =>
      ((s - k) * digamma (2⁻¹ * s + 0) + (s - k) * digamma ((-2⁻¹) * s + 0) -
        (s - k) * digamma (2⁻¹ * s + 2⁻¹) - (s - k) * digamma ((-2⁻¹) * s + 2⁻¹)) / 4 := by
  funext s
  rw [gammaOne_affine]
  ring

private theorem residue_pos (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun s : ℂ => (s - k) * gammaOne s) (𝓝[≠] (k : ℂ))
      (𝓝 ((-1 : ℂ) ^ k / 2)) := by
  rw [residue_expand]
  have hc : (-2⁻¹ : ℂ) ≠ 0 := by norm_num
  have t1 := regular_comp (c := 2⁻¹) (d := 0) (k := (k : ℂ))
    (not_pole_of_two_mul (j := k) (by push_cast; ring) (fun m => by omega))
  have t3 := regular_comp (c := 2⁻¹) (d := 2⁻¹) (k := (k : ℂ))
    (not_pole_of_two_mul (j := k + 1) (by push_cast; ring) (fun m => by omega))
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
  · subst hn
    have t2 := residue_comp n (c := -2⁻¹) (d := 0) (k := ((n + n : ℕ) : ℂ)) hc
      (by push_cast; ring)
    have t4 := regular_comp (c := -2⁻¹) (d := 2⁻¹) (k := ((n + n : ℕ) : ℂ))
      (not_pole_of_two_mul (j := 1 - 2 * n) (by push_cast; ring) (fun m => by omega))
    convert (((t1.add t2).sub t3).sub t4).div_const 4 using 2
    rw [Even.neg_one_pow ⟨n, rfl⟩]
    norm_num
  · subst hn
    have t2 := regular_comp (c := -2⁻¹) (d := 0) (k := ((2 * n + 1 : ℕ) : ℂ))
      (not_pole_of_two_mul (j := -(2 * n + 1)) (by push_cast; ring) (fun m => by omega))
    have t4 := residue_comp n (c := -2⁻¹) (d := 2⁻¹) (k := ((2 * n + 1 : ℕ) : ℂ)) hc
      (by push_cast; ring)
    convert (((t1.add t2).sub t3).sub t4).div_const 4 using 2
    rw [Odd.neg_one_pow ⟨n, rfl⟩]
    norm_num

private theorem gammaOne_neg (s : ℂ) : gammaOne (-s) = gammaOne s := by
  unfold gammaOne
  rw [neg_neg, show (1 + -s) / 2 = (1 - s) / 2 by ring, show (1 - -s) / 2 = (1 + s) / 2 by ring]
  ring

private theorem gammaOne_eq_reg {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * k) : gammaOne s = gammaOneReg s := by
  have h1 : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    apply hs (-m)
    rw [show s = 2 * (s / 2) by ring, h]
    push_cast
    ring
  have h2 : ∀ m : ℕ, -s / 2 ≠ -m := by
    intro m h
    apply hs m
    rw [show s = -(2 * (-s / 2)) by ring, h]
    push_cast
    ring
  unfold gammaOne gammaOneReg
  rw [digamma_apply_add_one _ h1, digamma_apply_add_one _ h2]
  rw [show (-s / 2)⁻¹ = -(s / 2)⁻¹ by rw [neg_div, inv_neg]]
  ring

private theorem analytic_reg : AnalyticOnNhd ℂ gammaOneReg {s : ℂ | ∀ k : ℤ, k ≠ 0 → s ≠ k} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs
  have a1 : AnalyticAt ℂ digamma (s / 2 + 1) := analyticAt_digamma fun m h => hs (-2 * m - 2)
    (by omega) (by rw [show s = 2 * (s / 2 + 1) - 2 by ring, h]; push_cast; ring)
  have a2 : AnalyticAt ℂ digamma (-s / 2 + 1) := analyticAt_digamma fun m h => hs (2 * m + 2)
    (by omega) (by rw [show s = -(2 * (-s / 2 + 1)) + 2 by ring, h]; push_cast; ring)
  have a3 : AnalyticAt ℂ digamma ((1 + s) / 2) := analyticAt_digamma fun m h => hs (-2 * m - 1)
    (by omega) (by rw [show s = 2 * ((1 + s) / 2) - 1 by ring, h]; push_cast; ring)
  have a4 : AnalyticAt ℂ digamma ((1 - s) / 2) := analyticAt_digamma fun m h => hs (2 * m + 1)
    (by omega) (by rw [show s = 1 - 2 * ((1 - s) / 2) by ring, h]; push_cast; ring)
  have b1 : AnalyticAt ℂ (fun s : ℂ => digamma (s / 2 + 1)) s :=
    a1.comp (f := fun s : ℂ => s / 2 + 1) (x := s) (by fun_prop (disch := norm_num))
  have b2 : AnalyticAt ℂ (fun s : ℂ => digamma (-s / 2 + 1)) s :=
    a2.comp (f := fun s : ℂ => -s / 2 + 1) (x := s) (by fun_prop (disch := norm_num))
  have b3 : AnalyticAt ℂ (fun s : ℂ => digamma ((1 + s) / 2)) s :=
    a3.comp (f := fun s : ℂ => (1 + s) / 2) (x := s) (by fun_prop (disch := norm_num))
  have b4 : AnalyticAt ℂ (fun s : ℂ => digamma ((1 - s) / 2)) s :=
    a4.comp (f := fun s : ℂ => (1 - s) / 2) (x := s) (by fun_prop (disch := norm_num))
  unfold gammaOneReg
  exact (((b1.add b2).sub b3).sub b4).div_const

private theorem reg_zero : gammaOneReg 0 = Complex.log 2 := by
  unfold gammaOneReg
  rw [show (0 : ℂ) / 2 + 1 = 1 by norm_num, show -(0 : ℂ) / 2 + 1 = 1 by norm_num,
    show (1 + (0 : ℂ)) / 2 = 1 / 2 by norm_num, show (1 - (0 : ℂ)) / 2 = 1 / 2 by norm_num,
    digamma_one, digamma_one_half]
  ring

/-- Evenness, regularization, holomorphy, the value at zero and MW’s residues `p(k)`. -/
theorem gammaOne_spec : GammaOneStatement := by
  refine ⟨gammaOne_neg, fun s hs => gammaOne_eq_reg hs, analytic_reg, reg_zero, ?_⟩
  intro k hk
  obtain ⟨k', rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hk' : k' ≠ 0 := by
      rintro rfl
      exact hk rfl
    have hv : gammaOneResidue (k' : ℤ) = (-1 : ℂ) ^ k' / 2 := by
      unfold gammaOneResidue
      rw [Int.sign_eq_one_of_pos (by omega)]
      simp
    rw [hv, Int.cast_natCast]
    exact residue_pos k' hk'
  · have hk' : k' ≠ 0 := by
      rintro rfl
      exact hk rfl
    have hmap : Tendsto (fun s : ℂ => -s) (𝓝[≠] (-(k' : ℂ))) (𝓝[≠] (k' : ℂ)) := by
      simpa only [Pi.neg_apply, neg_neg] using!
        ((hasDerivAt_id' (-(k' : ℂ))).neg).tendsto_nhdsNE (by simp)
    have h := ((residue_pos k' hk').comp hmap).neg
    have hv : gammaOneResidue (-(k' : ℤ)) = -((-1 : ℂ) ^ k' / 2) := by
      unfold gammaOneResidue
      rw [Int.sign_neg, Int.sign_eq_one_of_pos (by omega)]
      simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_one]
      ring
    rw [Int.cast_neg, Int.cast_natCast, hv]
    refine h.congr fun s => ?_
    simp only [Function.comp, gammaOne_neg]
    ring

end Langlands.Stabilization.Local.Archimedean
