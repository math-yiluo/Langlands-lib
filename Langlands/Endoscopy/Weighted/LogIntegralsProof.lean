import Langlands.Endoscopy.Weighted.LogIntegrals
import Langlands.Endoscopy.Weighted.PolynomialMomentsProof

/-! # Integrating products of logarithms with polynomial minorants -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted

universe u

private lemma abs_log_bound {m B a x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (ha : 0 < a)
    (hmx : m ≤ x) (hx : x ≤ B) : |Real.log x| ≤ max B a⁻¹ * m ^ (-a) := by
  have hpow : 1 ≤ m ^ (-a) := by
    simpa using Real.rpow_le_rpow_of_nonpos hm hm1 (neg_nonpos.mpr ha.le)
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      _ ≤ -(a⁻¹ * m ^ (-a)) := neg_le_neg (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (zero_le_one.trans hpow))
      _ = -m ^ (-a) / a := by rw [div_eq_mul_inv, neg_mul, mul_comm]
      _ ≤ Real.log m := Real.neg_rpow_div_le_log hm.le ha
      _ ≤ Real.log x := Real.log_le_log hm hmx
  · exact (Real.log_le_self (hm.le.trans hmx)).trans (hx.trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right
        (le_max_of_le_right (inv_nonneg.mpr ha.le)) hpow)))

/-- Half the moment exponent absorbs all logarithms and half remains for the cutoff. -/
theorem logWeightBound : LogWeightStatement := by
  intro Ω _ B δ hB hδ
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    refine ⟨1, one_pos, fun absolute x _ => ?_⟩
    simp [logWeight]
  | inr h =>
    have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    let a := δ / 2 / Fintype.card Ω
    have ha : 0 < a := div_pos (half_pos hδ) hn
    let A := max B a⁻¹
    have hA : 0 < A := lt_max_of_lt_left hB
    let C := A ^ Fintype.card Ω
    have hC : 0 < C := pow_pos hA _
    refine ⟨C, hC, fun absolute x hx => ?_⟩
    obtain ⟨j, hj, hmin⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
    let m := min 1 (x j)
    have hm : 0 < m := lt_min one_pos (hx j).1
    have hm1 : m ≤ 1 := min_le_left _ _
    have hmx (i : Ω) : m ≤ x i := (min_le_right _ _).trans (hmin i (Finset.mem_univ _))
    have hprod : |logWeight absolute x| ≤ C * m ^ (δ / 2 + -δ) := by
      have ha' : -a * (Fintype.card Ω : ℝ) = δ / 2 + -δ := by
        rw [neg_mul, show a * (Fintype.card Ω : ℝ) = δ / 2 from div_mul_cancel₀ _ hn.ne']
        ring
      unfold logWeight
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Ω, A * m ^ (-a) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
          intro i _
          have hi := abs_log_bound hm hm1 ha (hmx i) (hx i).2
          split <;> simpa only [abs_abs] using hi
        _ = C * m ^ (δ / 2 + -δ) := by
          rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.rpow_mul_natCast hm.le, ha']
    have hsum : m ^ (-δ) ≤ 1 + ∑ i, x i ^ (-δ) := by
      have hn0 (i : Ω) (_ : i ∈ Finset.univ) : 0 ≤ x i ^ (-δ) :=
        Real.rpow_nonneg (hx i).1.le _
      rcases le_total 1 (x j) with hj1 | hj1
      · rw [show m = 1 from min_eq_left hj1, Real.one_rpow]
        exact le_add_of_nonneg_right (Finset.sum_nonneg hn0)
      · rw [show m = x j from min_eq_right hj1]
        exact (Finset.single_le_sum hn0 hj).trans (le_add_of_nonneg_left zero_le_one)
    have hcut (t : ℝ) (ht : m ≤ t) :
        |logWeight absolute x| ≤ C * t ^ (δ / 2) * (1 + ∑ i, x i ^ (-δ)) := by
      rw [Real.rpow_add hm, ← mul_assoc] at hprod
      exact hprod.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le ht (half_pos hδ).le) hC.le)
        hsum (Real.rpow_nonneg hm.le _) (mul_nonneg hC.le (Real.rpow_nonneg (hm.le.trans ht) _)))
    refine ⟨by simpa using hcut 1 hm1, ?_⟩
    rintro t ⟨i, hi⟩
    exact hcut t ((hmx i).trans hi)

private lemma measurable_logIntegrand {X : Type u} [MeasurableSpace X] {Ω : Type} [Fintype Ω]
    (absolute : Ω → Bool) {φ : X → ℂ} (hφ : Measurable φ) {p : Ω → X → ℝ}
    (hp : ∀ i, Measurable (p i)) : Measurable (logIntegrand absolute φ p) := by
  have hw : Measurable (fun x => logWeight absolute fun i => p i x) := by
    unfold logWeight
    apply Finset.measurable_prod
    intro i _
    by_cases h : absolute i = true
    · simpa [h, Real.norm_eq_abs] using (hp i).log.norm
    · simpa [h] using (hp i).log
  exact hφ.mul (Complex.measurable_ofReal.comp hw)

/-- On a finite measure space, a common moment bound gives integrable majorants with
uniformly bounded mass. The same majorants work simultaneously at every cutoff. -/
private lemma log_majorants {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (Ω : Type) [Fintype Ω] {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) {M : ℝ≥0∞} (hM : M < ∞) :
    ∃ L : ℝ, 0 < L ∧ ∀ (absolute : Ω → Bool) (φ : X → ℂ), Measurable φ →
      (∀ᵐ x ∂ν, ‖φ x‖ ≤ B) → ∀ p : Ω → X → ℝ, (∀ i, Measurable (p i)) →
      (∀ᵐ x ∂ν, ∀ i, 0 < p i x ∧ p i x ≤ B) →
      (∀ i, (∫⁻ x, ENNReal.ofReal (p i x ^ (-δ)) ∂ν) ≤ M) →
      Integrable (logIntegrand absolute φ p) ν ∧ ∃ g : X → ℝ, Integrable g ν ∧
        (∫ x, g x ∂ν) ≤ L ∧ ∀ᵐ x ∂ν, 0 ≤ g x ∧ ∀ t : ℝ, (∃ i, p i x ≤ t) →
          ‖logIntegrand absolute φ p x‖ ≤ t ^ (δ / 2) * g x := by
  obtain ⟨A, hA, hweight⟩ := logWeightBound Ω B δ hB hδ
  let R := B * A * (ν.real Set.univ + ∑ _i : Ω, M.toReal)
  refine ⟨max 1 R, lt_max_of_lt_left one_pos, ?_⟩
  intro absolute φ hφ hφB p hp hpos hmom
  let f (i : Ω) (x : X) := p i x ^ (-δ)
  have hf (i : Ω) : Integrable (f i) ν ∧ (∫ x, f i x ∂ν) ≤ M.toReal := by
    have hnonneg : 0 ≤ᵐ[ν] f i := by
      filter_upwards [hpos] with x hx using Real.rpow_nonneg (hx i).1.le _
    have hmeas : AEStronglyMeasurable (f i) ν := ((hp i).pow_const _).aestronglyMeasurable
    refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).2 ((hmom i).trans_lt hM)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
    exact ENNReal.toReal_mono hM.ne (hmom i)
  let g (x : X) := B * A * (1 + ∑ i, f i x)
  have hone : Integrable (fun _ : X => (1 : ℝ)) ν := integrable_const 1
  have hsum := integrable_finsetSum Finset.univ (f := f) (fun i _ => (hf i).1)
  have hg : Integrable g ν := (hone.add hsum).const_mul _
  have hmass : (∫ x, g x ∂ν) ≤ R := by
    unfold g R
    rw [integral_const_mul, integral_add hone hsum, integral_const, smul_eq_mul, mul_one,
      integral_finsetSum Finset.univ (fun i _ => (hf i).1)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => (hf i).2))
      (mul_nonneg hB.le hA.le)
  have hbound : ∀ᵐ x ∂ν, ‖logIntegrand absolute φ p x‖ ≤ g x ∧ ∀ t : ℝ, (∃ i, p i x ≤ t) →
      ‖logIntegrand absolute φ p x‖ ≤ t ^ (δ / 2) * g x := by
    filter_upwards [hpos, hφB] with x hx hφx
    obtain ⟨hlog, hcut⟩ := hweight absolute (fun i => p i x) hx
    simp only [logIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    constructor
    · exact (mul_le_mul hφx hlog (abs_nonneg _) hB.le).trans_eq (mul_assoc _ _ _).symm
    · intro t ht
      refine (mul_le_mul hφx (hcut t ht) (abs_nonneg _) hB.le).trans_eq ?_
      unfold g f
      ring
  refine ⟨hg.mono' (measurable_logIntegrand absolute hφ hp).aestronglyMeasurable
    (hbound.mono fun _ hx => hx.1), g, hg, hmass.trans (le_max_right _ _), ?_⟩
  exact hbound.mono fun _ hx => ⟨(norm_nonneg _).trans hx.1, hx.2⟩

/-- The variation exponent depends only on the field and the degree bound. -/
theorem logIntegralEstimate : LogIntegralEstimateStatement.{u} := by
  intro F _ _ _ _ _ D
  obtain ⟨δ, hδ, hmoment⟩ := polynomialMoments.2.2 F D
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro ι Ω _ _ _ _ μ _ K hK c B hc hB
  obtain ⟨M, hM, hpoly⟩ := hmoment ι μ K hK c hc
  have hfin : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hmem := ae_restrict_mem (μ := μ) hK.isClosed.measurableSet
  obtain ⟨L, hL, hmajor⟩ := log_majorants (μ.restrict K) Ω hB hδ hM
  refine ⟨L + L, add_pos hL hL, ?_⟩
  intro absolute φ hφ hφB
  have hφae : ∀ᵐ x ∂μ.restrict K, ‖φ x‖ ≤ B := hmem.mono hφB
  have hdata (p : Ω → (ι → F) → ℝ) (hp : PolynomialMinorants K D c B p) (i : Ω) :
      (∀ᵐ x ∂μ.restrict K, 0 < p i x ∧ p i x ≤ B) ∧
        (∫⁻ x in K, ENNReal.ofReal (p i x ^ (-δ)) ∂μ) ≤ M := by
    obtain ⟨q, hq, hqc, hqp⟩ := (hp i).2
    obtain ⟨hnz, hbound⟩ := hpoly q hq hqc
    constructor
    · filter_upwards [hmem, ae_restrict_of_ae hnz] with x hx hne
      exact ⟨(norm_pos_iff.mpr hne).trans_le (hqp x hx).1, (hqp x hx).2⟩
    · refine le_trans (lintegral_mono_ae ?_) hbound
      filter_upwards [hmem, ae_restrict_of_ae hnz] with x hx hne
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr hne) (hqp x hx).1 (neg_nonpos.mpr hδ.le))
  have heach (p : Ω → (ι → F) → ℝ) (hp : PolynomialMinorants K D c B p) :=
    hmajor absolute φ hφ hφae p (fun i => (hp i).1)
      (ae_all_iff.mpr fun i => (hdata p hp i).1) (fun i => (hdata p hp i).2)
  intro p hp
  obtain ⟨hpint, g, hg, hgL, hpg⟩ := heach p hp
  refine ⟨hpint, ?_⟩
  intro q t hq ht hagree
  obtain ⟨hqint, k, hk, hkL, hqk⟩ := heach q hq
  have ht' := Real.rpow_nonneg ht (δ / 2)
  have hdiff : ∀ᵐ x ∂μ.restrict K, ‖logIntegrand absolute φ p x - logIntegrand absolute φ q x‖ ≤
      t ^ (δ / 2) * (g x + k x) := by
    filter_upwards [hmem, hpg, hqk] with x hx hgx hkx
    by_cases heq : ∀ i, p i x = q i x
    · have heq' : logIntegrand absolute φ p x = logIntegrand absolute φ q x := by
        unfold logIntegrand
        rw [funext heq]
      rw [heq', sub_self, norm_zero]
      exact mul_nonneg ht' (add_nonneg hgx.1 hkx.1)
    · obtain ⟨i, hi⟩ := not_forall.mp heq
      have hsmall := (hagree x hx i).resolve_left hi
      rw [mul_add]
      exact (norm_sub_le _ _).trans (add_le_add (hgx.2 t ⟨i, hsmall.1⟩) (hkx.2 t ⟨i, hsmall.2⟩))
  rw [← integral_sub hpint hqint]
  refine (norm_integral_le_of_norm_le ((hg.add hk).const_mul _) hdiff).trans ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add hg hk]
  rw [mul_comm (L + L)]
  exact mul_le_mul_of_nonneg_left (add_le_add hgL hkL) ht'

/-- Pointwise cutoff and integral variation estimates for products of logarithms. -/
theorem logIntegrals : LogIntegralsStatement.{u} :=
  ⟨logWeightBound, logIntegralEstimate⟩

end Langlands.Endoscopy.Weighted
