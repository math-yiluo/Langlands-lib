import Langlands.Analysis.HolomorphicMonodromyAmplitude
import Langlands.Analysis.HolomorphicSystemAbsoluteSeries

/-! # Absolute logarithmic series with holomorphic parameters -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Algebra

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In one logarithmic block, the amplitudes of the logarithmic polynomials are
jointly holomorphic in the parameters and exponentiated coordinates. -/
def HasLogarithmicParameterExponentialPolynomialForm (U : Set X) (r : ι → ℝ)
    (μ : ι → ℂ) (d : ι → ℕ) (F : X × (ι → ℂ) → E) : Prop :=
  ∃ Q : (ι → ℕ) → X × (ι → ℂ) → E,
    (∀ k, DifferentiableOn ℂ (Q k) (U ×ˢ logarithmicPolydisc r)) ∧
      ∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
        F (p, w) = Complex.exp (∑ i, μ i * w i) •
          ∑ k ∈ Fintype.piFinset (fun i => Finset.range (d i)),
            (∏ i, Ring.choose (logarithmicPeriodParameter w i) (k i)) • Q k (p, coordinateExp w)

/-- A jointly holomorphic cleared monodromy amplitude gives the exponential-polynomial
form, with the exponent shifted by the power used to clear the poles. -/
theorem hasLogarithmicParameterExponentialPolynomialForm_of_clearedAmplitude
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set X} {r : ι → ℝ}
    {χ : ι → ℂ} {N : ι → V →L[ℂ] V} {d : ι → ℕ}
    (hcomm : ∀ i j, Commute (N i) (N j)) (hN : ∀ i, N i ^ d i = 0)
    (v : V) {ev : X × (ι → ℂ) → V →L[ℂ] E} {m : ℕ}
    {Q : X × (ι → ℂ) → V →L[ℂ] E}
    (hQ : DifferentiableOn ℂ Q (U ×ˢ logarithmicPolydisc r))
    (hclear : ∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
      Q (p, coordinateExp w) = coordinateMonomial m (coordinateExp w) •
        logarithmicMonodromyAmplitude (fun t => ev (p, t)) χ N d hcomm w) :
    HasLogarithmicParameterExponentialPolynomialForm U r
      (fun i => Complex.log (χ i) / (2 * Real.pi * Complex.I) - (m : ℂ))
      d (fun q => ev q v) := by
  let a (k : ι → ℕ) := monodromyNilpotentMonomial N hcomm k v
  refine ⟨fun k q => Q q (a k), fun k => ?_, fun p hp w hw => ?_⟩
  · exact (ContinuousLinearMap.apply ℂ E (a k)).differentiable.comp_differentiableOn hQ
  have heval :
      Q (p, coordinateExp w)
          (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w) v) =
        coordinateMonomial m (coordinateExp w) • ev (p, w) v := by
    rw [hclear p hp w hw]
    exact congrArg (fun L : V →L[ℂ] E => coordinateMonomial m (coordinateExp w) • L v)
      (logarithmicMonodromyAmplitude_comp (ev := fun t => ev (p, t)) hcomm hN w)
  have hmonomial : coordinateMonomial m (coordinateExp w) =
      Complex.exp (∑ i, (m : ℂ) * w i) := by
    simp only [coordinateMonomial, coordinateExp, Complex.exp_sum, Complex.exp_nat_mul]
  rw [hmonomial, monodromyTuplePower_eq_sum] at heval
  simp only [smul_apply, sum_apply, map_smul, map_sum] at heval
  change ev (p, w) v = _
  rw [← inv_smul_smul₀ (Complex.exp_ne_zero (∑ i, (m : ℂ) * w i)) (ev (p, w) v),
    ← heval, smul_smul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [logarithmicPeriodParameter, div_eq_mul_inv]
    ring

/-- Taylor expansion gives an absolutely summable logarithmic series with coefficients
holomorphic in the parameters. -/
theorem HasLogarithmicParameterExponentialPolynomialForm.exists_normalSeries
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ E]
    {U : Set X} (hU : IsOpen U) {r : ι → ℝ} {μ : ι → ℂ} {d : ι → ℕ}
    {F : X × (ι → ℂ) → E} (h : HasLogarithmicParameterExponentialPolynomialForm U r μ d F) :
    ∃ c : (ι → ℕ) → (ι → ℕ) → X → E,
      (∀ k n, DifferentiableOn ℂ (c k n) U) ∧
        (∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
          HasSum (fun n => logarithmicSeriesTerm μ d (fun k j => c k j p) n w) (F (p, w)) ∧
            Summable (fun n => ‖logarithmicSeriesTerm μ d (fun k j => c k j p) n w‖)) ∧
        ∀ K ⊆ U, IsCompact K → ∀ w ∈ logarithmicDomain r,
          HasSummableMajorantOn K (fun n p =>
            logarithmicSeriesTerm μ d (fun k j => c k j p) n w) := by
  obtain ⟨Q, hQ, hF⟩ := h
  have hTaylor (k : ι → ℕ) :=
    hasNormallyConvergentPolydiscTaylorSeries hU (fun i => Real.exp_pos (r i)) (hQ k)
  choose c hc hcs hmaj using hTaylor
  suffices h : ∀ w ∈ logarithmicDomain r,
      (∀ p ∈ U, HasSum (fun n => logarithmicSeriesTerm μ d (fun k j => c k j p) n w) (F (p, w)) ∧
       Summable (fun n => ‖logarithmicSeriesTerm μ d (fun k j => c k j p) n w‖)) ∧
      ∀ K ⊆ U, IsCompact K → HasSummableMajorantOn K (fun n p =>
        logarithmicSeriesTerm μ d (fun k j => c k j p) n w) by
    exact ⟨c, hc, fun p hp w hw => (h w hw).1 p hp,
      fun K hK hcompact w hw => (h w hw).2 K hK hcompact⟩
  intro w hw
  have hz (i : ι) : ‖coordinateExp w i‖ < Real.exp (r i) :=
    (mapsTo_coordinateExp r hw i).2
  let e := Complex.exp (∑ i, μ i * w i)
  let b (k : ι → ℕ) := ∏ i, Ring.choose (logarithmicPeriodParameter w i) (k i)
  let t (k n : ι → ℕ) (p : X) := e • b k • (∏ i, coordinateExp w i ^ n i) • c k n p
  let s := Fintype.piFinset (fun i => Finset.range (d i))
  have hweight (n : ι → ℕ) :
      Complex.exp (∑ i, (μ i + (n i : ℂ)) * w i) =
        e * ∏ i, coordinateExp w i ^ n i := by
    simp only [e, add_mul, Finset.sum_add_distrib, Complex.exp_add, Complex.exp_sum,
      coordinateExp, Complex.exp_nat_mul]
  have hterm (n : ι → ℕ) (p : X) :
      logarithmicSeriesTerm μ d (fun k j => c k j p) n w = ∑ k ∈ s, t k n p := by
    simp only [logarithmicSeriesTerm, hweight, s, b, t, Finset.smul_sum, smul_smul, mul_assoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (∏ i, coordinateExp w i ^ n i)]
  refine ⟨fun p hp => ?_, fun K hK hcompact => ?_⟩
  · have hsum (k : ι → ℕ) : HasSum (fun n => t k n p) (e • b k • Q k (p, coordinateExp w)) :=
      (((hcs k p hp (coordinateExp w) hz).1.const_smul (b k)).const_smul e)
    have habs (k : ι → ℕ) : Summable fun n => ‖t k n p‖ := by
      simpa only [t, norm_smul] using
        (((hcs k p hp (coordinateExp w) hz).2.mul_left ‖b k‖).mul_left ‖e‖)
    refine ⟨?_, ?_⟩
    · rw [hF p hp w hw, Finset.smul_sum]
      simp only [hterm]
      exact hasSum_sum (s := s) (fun k _ => hsum k)
    · simp only [hterm]
      exact (summable_sum (s := s) fun k _ => habs k).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  · simp only [hterm]
    exact HasSummableMajorantOn.sum s (u := t) fun k _ =>
      ((hmaj k K hK hcompact _ hz).smul (b k)).smul e

/-- Taylor expansion gives an absolutely summable logarithmic series with coefficients
holomorphic in the parameters. -/
theorem HasLogarithmicParameterExponentialPolynomialForm.exists_absoluteSeries
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ E]
    {U : Set X} (hU : IsOpen U) {r : ι → ℝ} {μ : ι → ℂ} {d : ι → ℕ}
    {F : X × (ι → ℂ) → E} (h : HasLogarithmicParameterExponentialPolynomialForm U r μ d F) :
    ∃ c : (ι → ℕ) → (ι → ℕ) → X → E,
      (∀ k n, DifferentiableOn ℂ (c k n) U) ∧
        ∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
          HasSum (fun n => logarithmicSeriesTerm μ d (fun k j => c k j p) n w) (F (p, w)) ∧
            Summable (fun n => ‖logarithmicSeriesTerm μ d (fun k j => c k j p) n w‖) := by
  obtain ⟨c, hc, hcs, _⟩ := h.exists_normalSeries hU
  exact ⟨c, hc, hcs⟩

end Langlands.Analysis
