import Langlands.Analysis.HalfLineExponentialDecayRate
import Langlands.Shimura.Unitary.HarrisBallHaarSquareIntegrability
import Batteries.Tactic.OpenPrivate

/-! # Strict decay of square-integrable Harris radial coefficients -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis
open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.UniversalEnveloping (lieActionSpan)
open private hasDerivAt_coefficient_split hasDerivAt_normalizedCoefficient
  from Langlands.Shimura.Unitary.HarrisBallCoefficientSquareIntegrability
open private halfLineExponentialDecayRateSubmodule from Langlands.Analysis.HalfLineExponentialDecayRate
open private memLp_exponential_decay from Langlands.Shimura.Unitary.HarrisBallRadialIntegrability

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V]

local notation "m" => (r + 1 : ℕ)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "unitaryInclusion" => harrisUnitaryLieInclusion (r + 2) I
local notation "realForm" => harrisUnitaryLieRealForm (r + 2) I d
local notation "ray" => volume.restrict (Ioi (1 : ℝ))

variable (U : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "coeff" => harrisBallCoefficient U j
local notation "w" => harrisBallNormalizedCoefficientMap U j
local notation "π₀" => LieHom.toLinearMap (π.comp unitaryInclusion)
local notation "πW" => π.comp (harrisWittLie d r)
local notation "N" => positiveCoinvariantSpan (πW)

variable (hU : ∀ (g : HarrisUnitaryGroup (r + 2) I d) (x y : E),
    inner ℂ (U g x) (U g y) = inner ℂ x y)
  (hd : HarrisUnitaryDifferentiates U j π)

include hU hd in
private theorem continuous_harrisBallCoefficient (x y : V) :
    Continuous (fun t => coeff t x y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_coefficient_split U j π hU hd t x y).continuousAt

include hU hd in
private theorem positiveCoinvariantSpan_le_normalizedCoefficientDecay
    (hL2 : ∀ x y, MemLp (w y x) 2 ray) (y : V) :
    N ≤ (halfLineExponentialDecayRateSubmodule 1).comap (w y) := by
  let S := (halfLineExponentialDecayRateSubmodule 1).comap (w y)
  have hbounded (x v : V) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ‖w v x t‖ ≤ B := by
    have hc (z : V) : Continuous (w v z) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_normalizedCoefficient U j π hU hd t z v).continuousAt
    let g : ℝ → ℂ := fun t => (m : ℂ) * w v x t - w v (πW (splitElement a b) x) t
    have hg : MemLp g 2 ray := ((hL2 x v).const_smul (m : ℂ)).sub (hL2 _ v)
    exact exists_norm_le_of_memLp_two_of_hasDerivAt (hL2 x v) hg
      ((continuous_const.mul (hc x)).sub (hc _))
      (fun t => hasDerivAt_normalizedCoefficient U j π hU hd t x v)
  unfold positiveCoinvariantSpan lieActionSpan
  refine iSup_le fun Y => ?_
  rintro _ ⟨x, rfl⟩
  change πW (Y : Mat) x ∈ S
  have hsingle (i l : Fin (r + 2)) :
      πW (Matrix.single i l ((Y : Mat) i l)) x ∈ S := by
    by_cases hpos : weight a b l < weight a b i
    · let z := (Y : Mat) i l
      let X := HarrisUnitaryLieAlgebra.mk (harrisWittLie d r (Matrix.single i l z)).matrices
      let F := realForm
      let y' := π₀ (F.incl (F.re X) - Complex.I • F.incl (F.im X)) y
      let k : ℝ := (weight a b i : ℝ) - (weight a b l : ℝ)
      have hk : 1 ≤ k := by
        have h : (1 : ℤ) ≤ weight a b i - weight a b l := by omega
        dsimp only [k]
        exact_mod_cast h
      have hkey (t : ℝ) : coeff t (πW (Matrix.single i l z) x) y =
          -(Real.exp (-t * k) : ℂ) * coeff t x y' :=
        harrisBallCoefficient_witt_single U j π₀ hU hd t i l z x y
      obtain ⟨B, hB, hbound⟩ := hbounded x y'
      refine ⟨B, hB, fun t ht => ?_⟩
      have hnorm : ‖w y (πW (Matrix.single i l z) x) t‖ =
          Real.exp (-k * t) * ‖w y' x t‖ := by
        change ‖exponentialDamp (-(m : ℝ)) (fun s => coeff s (πW (Matrix.single i l z) x) y) t‖ =
          Real.exp (-k * t) * ‖exponentialDamp (-(m : ℝ)) (fun s => coeff s x y') t‖
        rw [norm_exponentialDamp, norm_exponentialDamp, hkey, norm_mul, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-t * k)).le]
        rw [show -t * k = -k * t by ring, mul_left_comm]
      change ‖w y (πW (Matrix.single i l z) x) t‖ ≤ _
      rw [hnorm]
      calc
        _ ≤ Real.exp (-k * t) * B := mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
        _ ≤ Real.exp (-(1 : ℝ) * t) * B := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hk) (by linarith))) hB
        _ = _ := mul_comm _ _
    · rw [mem_positive.mp Y.property i l (le_of_not_gt hpos), Matrix.single_zero, map_zero,
        LinearMap.zero_apply]
      exact S.zero_mem
  have hsum : πW (Y : Mat) x = ∑ i, ∑ l, πW (Matrix.single i l ((Y : Mat) i l)) x := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y : Mat)]
    simp only [map_sum, LinearMap.sum_apply]
  rw [hsum]
  exact S.sum_mem fun i _ => S.sum_mem fun l _ => hsingle i l

/-- In the Harris ball chart, radial square integrability and finite positive Witt
coinvariants imply that the normalized coefficients decay with a common positive rate. -/
def HarrisBallNormalizedCoefficientExponentialDecayStatement : Prop :=
  ∀ [FiniteDimensional ℂ (V ⧸ N)],
    (∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y) →
    HarrisUnitaryDifferentiates U j π →
    (∀ x y, MemLp (fun t => coeff t x y) 2 (harrisBallRadialMeasure m)) →
    ∃ η : ℝ, 0 < η ∧ ∀ x y, HasHalfLineExponentialDecayAtRate η (w y x)

theorem harrisBallNormalizedCoefficientExponentialDecay :
    HarrisBallNormalizedCoefficientExponentialDecayStatement U j π := by
  intro _ hU hd hradial
  have hL2 (x y : V) : MemLp (w y x) 2 ray :=
    (memLp_two_harrisBallRadialMeasure_iff (Nat.succ_pos r)
      (continuous_harrisBallCoefficient U j π hU hd x y)).mp (hradial x y)
  obtain ⟨η, hη, _, hbound⟩ := halfLineFiniteQuotientExponentialDecay
    (πW (splitElement a b)) (N).mkQ (positiveCoinvariantSplit (πW)) (m : ℝ) 1 zero_lt_one
    (N).mkQ_surjective (fun z => (positiveCoinvariantSplit_mkQ (πW) z).symm)
  refine ⟨η, hη, fun x y => hbound (w y) (fun z => hL2 z y) (fun z hz => ?_) (fun z t => ?_) x⟩
  · exact positiveCoinvariantSpan_le_normalizedCoefficientDecay U j π hU hd hL2 y
      ((Submodule.Quotient.mk_eq_zero N).mp hz)
  · exact hasDerivAt_normalizedCoefficient U j π hU hd t z y

include hU hd in
/-- There is a common exponent strictly between one and two at which every
square-integrable radial coefficient in this family belongs to `Lᵖ`. -/
theorem exists_memLp_subquadratic_harrisBallCoefficient [FiniteDimensional ℂ (V ⧸ N)]
    (hradial : ∀ x y, MemLp (fun t => coeff t x y) 2 (harrisBallRadialMeasure m)) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧
      ∀ x y, MemLp (fun t => coeff t x y) (ENNReal.ofReal p) (harrisBallRadialMeasure m) := by
  obtain ⟨η, hη, hbound⟩ := harrisBallNormalizedCoefficientExponentialDecay U j π hU hd hradial
  have hm : 0 < (m : ℝ) := by positivity
  have hmη : 0 < (m : ℝ) + η := add_pos hm hη
  let p : ℝ := 1 + (m : ℝ) / ((m : ℝ) + η)
  have hp₁ : 1 < p := lt_add_of_pos_right _ (div_pos hm hmη)
  have hp₂ : p < 2 := by
    have h := (div_lt_one hmη).mpr (lt_add_of_pos_right _ hη)
    dsimp [p]
    linarith
  have hp : 0 < p := zero_lt_one.trans hp₁
  let γ : ℝ := (m : ℝ) + η - 2 * (m : ℝ) / p
  have hγ : 0 < γ := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hp).mpr
    have heq : ((m : ℝ) + η) * p = ((m : ℝ) + η) + (m : ℝ) := by
      dsimp [p]
      rw [mul_add, mul_one, mul_comm ((m : ℝ) + η), div_mul_cancel₀ _ hmη.ne']
    rw [heq]
    linarith
  refine ⟨p, hp₁, hp₂, fun x y => ?_⟩
  let f : ℝ → ℂ := fun t => coeff t x y
  have hf : Continuous f := continuous_harrisBallCoefficient U j π hU hd x y
  apply (memLp_harrisBallRadialMeasure_iff (Nat.succ_pos r) hf hp).mpr
  obtain ⟨B, hB, h⟩ := hbound x y
  have hmaj := (memLp_exponential_decay hγ hp).const_smul (B : ℂ)
  refine hmaj.norm.mono' (continuous_exponentialDamp hf _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hnorm : ‖exponentialDamp (-(2 * (m : ℝ) / p)) f t‖ =
      Real.exp ((2 * (m : ℝ) / p - (m : ℝ)) * t) * ‖w y x t‖ := by
    change ‖exponentialDamp _ f t‖ = _ * ‖exponentialDamp (-(m : ℝ)) f t‖
    rw [norm_exponentialDamp, norm_exponentialDamp, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hnorm]
  calc
    _ ≤ Real.exp ((2 * (m : ℝ) / p - (m : ℝ)) * t) * (B * Real.exp (-η * t)) :=
      mul_le_mul_of_nonneg_left (h t ht.le) (Real.exp_pos _).le
    _ = ‖(B : ℂ) • (Real.exp (-γ * t) : ℂ)‖ := by
      rw [norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hB,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
      congr 2
      dsimp [γ]
      ring

end Langlands.Shimura
