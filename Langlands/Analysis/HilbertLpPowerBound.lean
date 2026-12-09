import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Hilbert operator bounds from integrable moment majorants -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

variable {X : Type u} [MeasurableSpace X] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem lintegral_mul_le_of_one_two (μ : Measure X) {p : ℝ} (hp : 2 < p)
    {c d : X → ℝ≥0∞} (hc : AEMeasurable c μ) (hd : AEMeasurable d μ) :
    ∫⁻ x, c x * d x ∂μ ≤
      (∫⁻ x, c x ^ p ∂μ) ^ (1 / p) *
        (∫⁻ x, d x ∂μ) ^ (1 - 2 / p) * (∫⁻ x, d x ^ (2 : ℝ) ∂μ) ^ (1 / p) := by
  let q : ℝ := (1 - 2 / p)⁻¹
  have hp0 : 0 < p := by linarith
  have hθ : 0 < 1 - 2 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hq : 1 / q = 1 - 2 / p := by simp [q]
  have hhalf : (p / 2)⁻¹ = 2 / p := by ring
  have hpq : (p / 2).HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    rw [← one_div q, hq, hhalf]
    ring
  have htwo : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hsum : 2 / p + (1 - 2 / p) = 1 := by ring
  have hsplit (x : X) : c x * d x = (c x * d x ^ (2 / p)) * d x ^ (1 - 2 / p) := by
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hθ.le, hsum, ENNReal.rpow_one]
  have hrexp : 2 / p * (p / 2) = 1 := by field_simp [hp0.ne']
  have hqexp : (1 - 2 / p) * q = 1 := mul_inv_cancel₀ hθ.ne'
  have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hc.mul (hd.pow_const (2 / p))) (hd.pow_const (1 - 2 / p))
  change (∫⁻ x, (c x * d x ^ (2 / p)) * d x ^ (1 - 2 / p) ∂μ) ≤
      (∫⁻ x, (c x * d x ^ (2 / p)) ^ (p / 2) ∂μ) ^ (1 / (p / 2)) *
        (∫⁻ x, (d x ^ (1 - 2 / p)) ^ q ∂μ) ^ (1 / q) at hmain
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p / 2),
    ← ENNReal.rpow_mul, hrexp, hqexp, ENNReal.rpow_one, one_div (p / 2), hhalf, hq] at hmain
  have hhalfexp : p / 2 * 2 = p := by ring
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ htwo (hc.pow_const (p / 2)) hd
  simp_rw [← ENNReal.rpow_mul, hhalfexp] at hcs
  simp_rw [hsplit] at ⊢
  refine hmain.trans ?_
  calc
    _ ≤ (((∫⁻ x, c x ^ p ∂μ) ^ (1 / (2 : ℝ))) *
        (∫⁻ x, d x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 / p) *
          (∫⁻ x, d x ∂μ) ^ (1 - 2 / p) := by
      gcongr
      exact hcs
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 2 / p), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show 1 / (2 : ℝ) * (2 / p) = 1 / p by ring]
      ac_rfl

private theorem norm_inner_pow_double (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (v : H) (k : ℕ) : ‖⟪v, (T ^ (k * 2)) v⟫_ℂ‖ = ‖(T ^ k) v‖ ^ 2 := by
  have hTk : star (T ^ k) = T ^ k := by rw [star_pow, hT.star_eq]
  rw [pow_mul, pow_two]
  change ‖⟪v, (T ^ k) ((T ^ k) v)⟫_ℂ‖ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hTk, ← inner_self_re_eq_norm, ← norm_sq_eq_re_inner]

private theorem norm_le_of_even_power_moments (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (S : Submodule ℂ H) (hS : Dense (S : Set H)) (R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ b : ℝ, R < b → ∀ v ∈ S, ∃ M : ℝ, ∀ n : ℕ,
      ‖⟪v, (T ^ (2 ^ (n + 1))) v⟫_ℂ‖ ≤ M * b ^ (2 ^ (n + 1))) : ‖T‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound T hR
  suffices h : ∀ v ∈ S, ‖T v‖ ≤ R * ‖v‖ by
    intro v
    let U : Set H := {x | ‖T x‖ ≤ R * ‖x‖}
    have hU : IsClosed U := isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm)
    have hsub : closure (S : Set H) ⊆ U := closure_minimal h hU
    exact hsub (hS v)
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  let s : ℂ := (‖v‖ : ℂ)⁻¹
  let u : H := s • v
  have hu : u ∈ S := S.smul_mem s hv
  have hvpos := norm_pos_iff.mpr hv0
  have hsn : ‖s‖ = ‖v‖⁻¹ := by simp [s]
  have hun : ‖u‖ = 1 := by rw [norm_smul, hsn, inv_mul_cancel₀ hvpos.ne']
  have hvu : ‖T u‖ ≤ R := by
    by_contra! hcontra
    obtain ⟨b, hb, hbu⟩ := exists_between hcontra
    have hb0 := hR.trans_lt hb
    obtain ⟨M, hM⟩ := hm b hb u hu
    let a (n : ℕ) := ‖⟪u, (T ^ (2 ^ (n + 1))) u⟫_ℂ‖
    have ha (n : ℕ) : a n ^ 2 ≤ a (n + 1) := by
      have he : a (n + 1) = ‖(T ^ (2 ^ (n + 1))) u‖ ^ 2 := by
        simpa only [a, pow_succ (2 : ℕ) (n + 1)] using
          norm_inner_pow_double T hT u (2 ^ (n + 1))
      rw [he]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [a, hun, one_mul] using norm_inner_le_norm u ((T ^ (2 ^ (n + 1))) u)
    have ha0 : a 0 = ‖T u‖ ^ 2 := by
      simpa only [a, Nat.zero_add, pow_one, one_mul] using norm_inner_pow_double T hT u 1
    have hin (n : ℕ) : a 0 ^ (2 ^ n) ≤ a n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (2 : ℕ), pow_mul]
        exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2).trans (ha n)
    have hb2 : 0 < b ^ 2 := by positivity
    have hgt : 1 < a 0 / b ^ 2 := by
      rw [one_lt_div hb2, ha0]
      exact pow_lt_pow_left₀ hbu hb0.le (by decide : 2 ≠ 0)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
    have hn' := hn.trans_le (pow_le_pow_right₀ hgt.le n.lt_two_pow_self.le)
    have hup : (a 0 / b ^ 2) ^ (2 ^ n) ≤ M := by
      rw [div_pow, div_le_iff₀ (pow_pos hb2 _), ← pow_mul, mul_comm 2, ← pow_succ]
      exact (hin n).trans (hM n)
    exact hn'.not_ge hup
  have hnorm : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by rw [map_smul, norm_smul, hsn]
  rw [hnorm, ← div_eq_inv_mul, div_le_iff₀ hvpos] at hvu
  exact hvu

/-- A self-adjoint operator is bounded by the square-root growth rate of the second
moments of densities majorizing its dyadic matrix moments, when the coefficient
used against the densities has finite moments of every order strictly above two. -/
def HilbertLpPowerBoundStatement (μ : Measure X) : Prop :=
  ∀ (T : H →L[ℂ] H), IsSelfAdjoint T →
  ∀ (S : Submodule ℂ H), Dense (S : Set H) →
  ∀ (A B C : ℝ), 0 < A → 0 < B → 0 < C →
    (∀ v ∈ S, ∃ c : X → ℝ≥0∞, AEMeasurable c μ ∧
      (∀ p : ℝ, 2 < p → (∫⁻ x, c x ^ p ∂μ) < ⊤) ∧
      ∀ n : ℕ, ∃ d : X → ℝ≥0∞, AEMeasurable d μ ∧
        (∫⁻ x, d x ∂μ) ≤ ENNReal.ofReal (A ^ (2 ^ (n + 1))) ∧
        (∫⁻ x, d x ^ (2 : ℝ) ∂μ) ≤ ENNReal.ofReal (C * (B ^ 2) ^ (2 ^ (n + 1))) ∧
        ENNReal.ofReal ‖⟪v, (T ^ (2 ^ (n + 1))) v⟫_ℂ‖ ≤ ∫⁻ x, c x * d x ∂μ) →
    ‖T‖ ≤ B

private theorem pow_rpow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (s : ℝ) :
    (x ^ k) ^ s = (x ^ s) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

theorem hilbertLpPowerBound (μ : Measure X) : HilbertLpPowerBoundStatement (H := H) μ := by
  intro T hT S hS A B C hA hB hC h
  apply norm_le_of_even_power_moments T hT S hS B hB.le
  intro b hb v hv
  let R (p : ℝ) := A ^ (1 - 2 / p) * (B ^ 2) ^ (1 / p)
  have hRc : ContinuousAt R 2 := by
    unfold R
    have ht : (2 : ℝ) ≠ 0 := by norm_num
    exact ((Real.continuousAt_const_rpow hA.ne').comp (by fun_prop (disch := assumption))).mul
      ((Real.continuousAt_const_rpow (pow_pos hB 2).ne').comp (by fun_prop (disch := assumption)))
  have hR2 : R 2 = B := by
    unfold R
    rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hB.le]
    norm_num
  obtain ⟨p, hp, hpR⟩ : ∃ p : ℝ, 2 < p ∧ R p < b := by
    have hevent : ∀ᶠ p in 𝓝 (2 : ℝ), R p < b := hRc.eventually (gt_mem_nhds (hR2 ▸ hb))
    have hgt : ∀ᶠ p in 𝓝[>] (2 : ℝ), 2 < p := self_mem_nhdsWithin
    have hwin : ∀ᶠ p in 𝓝[>] (2 : ℝ), 2 < p ∧ R p < b :=
      hgt.and (hevent.filter_mono nhdsWithin_le_nhds)
    exact hwin.exists
  have hp0 : 0 < p := by linarith
  have hθ : 0 ≤ 1 - 2 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  obtain ⟨c, hc, hcp, hd⟩ := h v hv
  let J := ∫⁻ x, c x ^ p ∂μ
  have hJ : J < ⊤ := hcp p hp
  let M := J.toReal ^ (1 / p) * C ^ (1 / p)
  have hM : 0 ≤ M := by positivity
  refine ⟨M, fun n => ?_⟩
  obtain ⟨d, hdm, hd₁, hd₂, hdom⟩ := hd n
  set k : ℕ := 2 ^ (n + 1)
  have hestimate : ENNReal.ofReal ‖⟪v, (T ^ k) v⟫_ℂ‖ ≤
      J ^ (1 / p) * (ENNReal.ofReal (A ^ k)) ^ (1 - 2 / p) *
        (ENNReal.ofReal (C * (B ^ 2) ^ k)) ^ (1 / p) := by
    refine hdom.trans ((lintegral_mul_le_of_one_two μ hp hc hdm).trans ?_)
    gcongr
  have hre : J ^ (1 / p) * (ENNReal.ofReal (A ^ k)) ^ (1 - 2 / p) *
      (ENNReal.ofReal (C * (B ^ 2) ^ k)) ^ (1 / p) = ENNReal.ofReal (M * R p ^ k) := by
    rw [← ENNReal.ofReal_toReal hJ.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity : 0 ≤ 1 / p),
      ENNReal.ofReal_rpow_of_pos (pow_pos hA k),
      ENNReal.ofReal_rpow_of_pos (mul_pos hC (pow_pos (pow_pos hB 2) k)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold M R
    rw [Real.mul_rpow hC.le (by positivity), pow_rpow A hA.le,
      pow_rpow (B ^ 2) (by positivity), mul_pow]
    ring
  have hBnd : ‖⟪v, (T ^ k) v⟫_ℂ‖ ≤ M * R p ^ k := by
    rw [hre] at hestimate
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M * R p ^ k)).mp hestimate
  exact hBnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [R]; positivity) hpR.le _) hM)

end Langlands.Analysis
