import Langlands.Endoscopy.Weighted.ChamberWeight
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Signed chamber weights on regular lines and their logarithmic expansion -/

noncomputable section
open Filter Topology Module fwdDiff

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

private lemma exp_slope (c : ℂ) :
    Tendsto (fun t : ℝ => (Complex.exp ((t : ℂ) * c) - 1) / (t : ℂ)) (𝓝[≠] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa using (((hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const c).cexp.comp_ofReal)
  simpa [Complex.real_smul, div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma diff_exp (b d q : ℂ) (n : ℕ) (x : ℂ) :
    Δ_[(1 : ℂ)]^[n] (fun y => Complex.exp (y * b) * d / q) x =
      (Complex.exp b - 1) ^ n * Complex.exp (x * b) * d / q := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, add_mul, one_mul, Complex.exp_add,
      pow_succ]
    ring

private lemma tendsto_diff (F : ℝ → ℂ → ℂ) (g : ℂ → ℂ)
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun t => F t r) (𝓝[≠] 0) (𝓝 (g r)))
    (k : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun t => Δ_[(1 : ℂ)]^[k] (F t) r) (𝓝[≠] 0) (𝓝 (Δ_[(1 : ℂ)]^[k] g r)) := by
  induction k generalizing r with
  | zero => exact h r hr
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      (ih (r + 1) (by positivity)).sub (ih r hr)

/-- The prescribed limit determines the coefficient at the order of the pole.
Taking differences at strictly positive multiples of the step avoids sampling at zero. -/
private lemma exp_sum_limit {ι : Type*} (s : Finset ι) (c d : ι → ℂ) (n : ℕ) (L : ℂ)
    (h : Tendsto (fun t : ℝ => ∑ i ∈ s, Complex.exp ((t : ℂ) * c i) * d i / (t : ℂ) ^ n)
      (𝓝[≠] 0) (𝓝 L)) :
    L = (n.factorial : ℂ)⁻¹ * ∑ i ∈ s, c i ^ n * d i := by
  let F (t : ℝ) : ℂ → ℂ :=
    ∑ i ∈ s, fun x : ℂ => Complex.exp (x * ((t : ℂ) * c i)) * d i / (t : ℂ) ^ n
  have hF (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t => F t r) (𝓝[≠] 0) (𝓝 (L * (r : ℂ) ^ n)) := by
    have hrt : Tendsto (fun t : ℝ => r * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0)).const_mul r
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero hr.ne' ht
    refine ((h.comp hrt).mul_const ((r : ℂ) ^ n)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Function.comp_apply, F, Finset.sum_apply, Finset.sum_mul, Complex.ofReal_mul,
      mul_pow, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  have hpoly : Tendsto (fun t => Δ_[(1 : ℂ)]^[n] (F t) 1) (𝓝[≠] 0)
      (𝓝 (L * (n.factorial : ℂ))) := by
    have hp := tendsto_diff F (L • fun x : ℂ => x ^ n) hF n 1 one_pos
    simpa only [Complex.ofReal_one, fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial,
      Pi.smul_apply, smul_eq_mul, Pi.natCast_apply] using hp
  have hexp : Tendsto (fun t => Δ_[(1 : ℂ)]^[n] (F t) 1) (𝓝[≠] 0)
      (𝓝 (∑ i ∈ s, c i ^ n * d i)) := by
    simp only [F, fwdDiff_iter_finsetSum, Finset.sum_apply, diff_exp, one_mul]
    refine tendsto_finsetSum s fun i _ => ?_
    have he : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * c i)) (𝓝[≠] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * c i) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hd := (((exp_slope (c i)).pow n).mul he).mul_const (d i)
    rw [mul_one] at hd
    exact hd.congr fun t => by rw [div_pow]; ring
  rw [← tendsto_nhds_unique hpoly hexp, mul_left_comm, inv_mul_cancel₀, mul_one]
  exact_mod_cast (Nat.factorial_ne_zero n)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}

private lemma theta_line (hR : IsRootSet R) (ha : IsLeviSpace R a) {P : Finset E}
    (hP : P ∈ parabolics R a) (Λ : StrongDual ℝ a) (t : ℝ) :
    theta a P (t • Λ) = (t : ℂ) ^ finrank ℝ (relativeSpace R a) * theta a P Λ := by
  rw [finrank_eq_card_basis (chamberBasis hR ha hP)]
  simp only [theta, thetaOf, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm Complex.I, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [mul_left_comm]

private lemma tendsto_line (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Λ : StrongDual ℝ a} (hΛ : Λ ∈ weightRegular R a) :
    Tendsto (fun t : ℝ => t • Λ) (𝓝[≠] 0) (𝓝[weightRegular R a] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0)).smul (tendsto_const_nhds (x := Λ))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro P hP
    rw [theta_line hR ha hP]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)) (hΛ P hP)

/-- The common translation can be removed before taking the regular limit, without
requiring a family hypothesis for the translated heights. -/
private lemma tendsto_remove_shift {H G : Finset E → a} {z : a} {L : ℂ}
    (h : Tendsto (cM R a (heightFamily a H)) (𝓝[weightRegular R a] 0) (𝓝 L))
    (hshift : ∀ P ∈ parabolics R a, H P = z + G P) :
    Tendsto (cM R a (heightFamily a G)) (𝓝[weightRegular R a] 0) (𝓝 L) := by
  have hg (P) (hP : P ∈ parabolics R a) : G P = -z + H P := by
    rw [hshift P hP, neg_add_cancel_left]
  have hc : Continuous fun Λ : StrongDual ℝ a => Complex.exp (-(Complex.I * (Λ (-z) : ℂ))) := by
    fun_prop
  have he := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := weightRegular R a))).mul h
  simp only [zero_apply, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, one_mul] at he
  exact he.congr fun Λ => (cM_heightFamily_shift hg Λ).symm

/-- The signed weight is the term of degree equal to the relative rank in any regular direction. -/
theorem rayFormula : RayStatement.{u} := by
  intro E _ _ _ R a hR ha
  have hd := dense_weightRegular hR ha
  have : (𝓝[weightRegular R a] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hd 0)
  refine ⟨hd.nonempty, fun H hH => ?_⟩
  obtain ⟨L, hL⟩ := exists_tendsto_cM hR ha hH
  have hw : twistedWeight R a H = L := hL.limUnder_eq
  rw [hw]
  refine ⟨hL, fun Λ hΛ z G hshift => ?_⟩
  apply exp_sum_limit (parabolics R a) (fun P => -(Complex.I * (Λ (G P) : ℂ)))
    (fun P => (theta a P Λ)⁻¹) (finrank ℝ (relativeSpace R a))
  refine ((tendsto_remove_shift hL hshift).comp (tendsto_line hR ha hΛ)).congr fun t => ?_
  unfold Function.comp cM
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [heightFamily, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_left_comm Complex.I, ← mul_neg, theta_line hR ha hP, mul_inv]
  ring

omit [FiniteDimensional ℝ E] in
private lemma log_power {Ω : Type} [Fintype Ω] (Λ : StrongDual ℝ a) (Y : Ω → a)
    (x : Ω → ℝ) (n : ℕ) :
    (-(Complex.I * (Λ (∑ ω, Real.log (x ω) • Y ω) : ℂ))) ^ n =
      ∑ j : Fin n → Ω, (∏ k, -(Complex.I * (Λ (Y (j k)) : ℂ))) *
        (logWeight (fun _ => false) (x ∘ j) : ℂ) := by
  have h : -(Complex.I * (Λ (∑ ω, Real.log (x ω) • Y ω) : ℂ)) =
      ∑ ω, -(Complex.I * (Λ (Y ω) : ℂ)) * (Real.log (x ω) : ℂ) := by
    rw [map_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [h, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]
  simp [logWeight, Complex.ofReal_prod]

/-- One regular direction supplies the coefficients for every specialization of the heights. -/
theorem logExpansion : LogStatement.{u} := by
  intro E _ _ _ R a hR ha Ω _ Y n
  obtain ⟨⟨Λ, hΛ⟩, hformula⟩ := rayFormula E R a hR ha
  refine ⟨fun j : Fin n → Ω => (n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
    (∏ k, -(Complex.I * (Λ (Y P (j k)) : ℂ))) * (theta a P Λ)⁻¹, ?_⟩
  intro x H z hH hz
  rw [(hformula H hH).2 Λ hΛ z (fun P => ∑ ω, Real.log (x ω) • Y P ω) hz, ray]
  simp only [log_power, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
  ring

/-- Regular spectral evaluation and the ordered logarithmic expansion of signed weights. -/
theorem chamberWeight : ChamberWeightStatement.{u} := ⟨rayFormula, logExpansion⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
