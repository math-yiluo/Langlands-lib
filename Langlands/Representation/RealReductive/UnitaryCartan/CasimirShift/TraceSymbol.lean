import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TraceCoordinates

/-! # The trace Casimir symbol in power-sum coordinates -/

noncomputable section

open Langlands.LinearLieGroup
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "val" => unitaryMatrices ι n p
local notation "V" => ι → Fin n → ℂ
local notation "J" => (ι × Fin n × Fin n) × Bool
local notation "D[" d "]" => leftInvariantDeriv (direction p d.1 d.2 : A)

/-- The contracted square drift for each power trace, as a function of coefficients. -/
def tracePowerDrift (i : ι) (k : ℕ) (c : V) : ℂ :=
  (k : ℂ) * ∑ b ∈ Finset.range k, powerTrace (k - b) (c i) * powerTrace b (c i)

omit [DecidableEq ι] in
theorem contDiff_tracePowerDrift (i : ι) (k : ℕ) :
    ContDiff ℝ ∞ (tracePowerDrift (n := n) i k) := by
  have h (b : ℕ) : ContDiff ℝ ∞ fun c : V => powerTrace b (c i) :=
    (contDiff_powerTrace b).comp (contDiff_apply ℝ _ i)
  change ContDiff ℝ ∞ fun c : V =>
    (k : ℂ) * ∑ b ∈ Finset.range k, powerTrace (k - b) (c i) * powerTrace b (c i)
  exact contDiff_const.mul (ContDiff.sum fun b _ => (h (k - b)).mul (h b))

omit [Fintype ι] [DecidableEq ι] in
private theorem powerTrace_characteristicCoordinates (i : ι) (k : ℕ) (M : A) :
    powerTrace k (characteristicCoordinates M i) = tracePower i k M :=
  powerTrace_charpoly k (M i)

theorem operator_tracePower_eq_drift (i : ι) (k : ℕ) (M : A) :
    operator p (tracePower i k) M = tracePowerDrift i k (characteristicCoordinates M) := by
  rw [operator_tracePower]
  simp only [tracePowerDrift, powerTrace_characteristicCoordinates]

/-- The contracted product of two complex power-trace derivatives. -/
def tracePowerSymbol (i j : ι) (k l : ℕ) (c : V) : ℂ :=
  if i = j then (k : ℂ) * l * powerTrace (k + l) (c i) else 0

private def differencePowerTrace (k l : ℕ) (c : Fin n → ℂ) : ℂ :=
  if l ≤ k then powerTrace (k - l) c else starRingEnd ℂ (powerTrace (l - k) c)

/-- The contracted product with the second complex power-trace derivative conjugated. -/
def tracePowerConjugateSymbol (i j : ι) (k l : ℕ) (c : V) : ℂ :=
  if i = j then -((k : ℂ) * l) * differencePowerTrace k l (c i) else 0

theorem contDiff_tracePowerSymbol (i j : ι) (k l : ℕ) :
    ContDiff ℝ ∞ (tracePowerSymbol (n := n) i j k l) := by
  change ContDiff ℝ ∞ fun c : V =>
    if i = j then (k : ℂ) * l * powerTrace (k + l) (c i) else 0
  by_cases h : i = j
  · have hs : ContDiff ℝ ∞ fun c : V => powerTrace (k + l) (c i) :=
      (contDiff_powerTrace _).comp (contDiff_apply ℝ _ i)
    simp only [ite_eq_left h]
    exact contDiff_const.mul hs
  · simp only [ite_eq_right h]
    exact contDiff_const

theorem contDiff_tracePowerConjugateSymbol (i j : ι) (k l : ℕ) :
    ContDiff ℝ ∞ (tracePowerConjugateSymbol (n := n) i j k l) := by
  have h (d : ℕ) : ContDiff ℝ ∞ fun c : V => powerTrace d (c i) :=
    (contDiff_powerTrace d).comp (contDiff_apply ℝ _ i)
  change ContDiff ℝ ∞ fun c : V =>
    if i = j then -((k : ℂ) * l) * differencePowerTrace k l (c i) else 0
  by_cases hij : i = j
  · have hs : ContDiff ℝ ∞ fun c : V => differencePowerTrace k l (c i) := by
      by_cases hl : l ≤ k
      · simpa only [differencePowerTrace, ite_eq_left hl] using h (k - l)
      · simp only [differencePowerTrace, ite_eq_right hl]
        exact Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp (h (l - k))
    simp only [ite_eq_left hij]
    exact contDiff_const.mul hs
  · simp only [ite_eq_right hij]
    exact contDiff_const

theorem sum_tracePower_deriv_mul (i j : ι) (k l : ℕ) (M : A) :
    ∑ d : J, squareWeight p d.1 • (D[d] (tracePower i k) M * D[d] (tracePower j l) M) =
      tracePowerSymbol i j k l (characteristicCoordinates M) := by
  have he (d : J) :
      D[d] (tracePower i k) M * D[d] (tracePower j l) M =
        ((k : ℂ) * l) * (traceDirection i (M i ^ k) (direction p d.1 d.2 : A) *
          traceDirection j (M j ^ l) (direction p d.1 d.2 : A)) := by
    rw [leftInvariantDeriv_tracePower, leftInvariantDeriv_tracePower]
    ring
  simp_rw [he, ← mul_smul_comm (x := (k : ℂ) * l), ← Finset.mul_sum]
  rw [sum_traceDirection_mul]
  by_cases hij : i = j
  · subst j
    simp [tracePowerSymbol, powerTrace_characteristicCoordinates, tracePower, pow_add]
  · simp [tracePowerSymbol, hij]

omit [Fintype ι] [DecidableEq ι] in
private theorem trace_power_mul_inverse (g : G) (i : ι) (k l : ℕ) :
    Matrix.trace (val g i ^ k * val g⁻¹ i ^ l) =
      differencePowerTrace k l (characteristicCoordinates (val g) i) := by
  let e : G →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g => val g i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  by_cases hl : l ≤ k
  · have h : g ^ k * g⁻¹ ^ l = g ^ (k - l) := by
      nth_rw 1 [show k = k - l + l by omega]
      rw [pow_add, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
    have he := congrArg e h
    simp only [map_mul, map_pow] at he
    change val g i ^ k * val g⁻¹ i ^ l = val g i ^ (k - l) at he
    rw [he, differencePowerTrace, ite_eq_left hl]
    exact (powerTrace_charpoly _ _).symm
  · have h : g ^ k * g⁻¹ ^ l = g⁻¹ ^ (l - k) := by
      nth_rw 1 [show l = k + (l - k) by omega]
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
    have he := congrArg e h
    simp only [map_mul, map_pow] at he
    change val g i ^ k * val g⁻¹ i ^ l = val g⁻¹ i ^ (l - k) at he
    rw [he, differencePowerTrace, ite_eq_right hl]
    simpa only [powerTrace_characteristicCoordinates, tracePower] using
      tracePower_inverse p i g (l - k)

theorem sum_tracePower_deriv_mul_conj (i j : ι) (k l : ℕ) (g : G) :
    ∑ d : J, squareWeight p d.1 •
        (D[d] (tracePower i k) (val g) * starRingEnd ℂ (D[d] (tracePower j l) (val g))) =
      tracePowerConjugateSymbol i j k l (characteristicCoordinates (val g)) := by
  have he (d : J) :
      D[d] (tracePower i k) (val g) * starRingEnd ℂ (D[d] (tracePower j l) (val g)) =
        -((k : ℂ) * l) * (traceDirection i (val g i ^ k) (direction p d.1 d.2 : A) *
          traceDirection j (val g⁻¹ j ^ l) (direction p d.1 d.2 : A)) := by
    rw [leftInvariantDeriv_tracePower, leftInvariantDeriv_tracePower, map_mul, map_natCast,
      conj_traceDirection]
    ring
  simp_rw [he, ← mul_smul_comm (x := -((k : ℂ) * l)), ← Finset.mul_sum]
  rw [sum_traceDirection_mul]
  by_cases hij : i = j
  · subst j
    simp [tracePowerConjugateSymbol, trace_power_mul_inverse p]
  · simp [tracePowerConjugateSymbol, hij]

end Langlands.RealReductive.UnitaryCasimir
