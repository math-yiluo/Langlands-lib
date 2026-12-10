import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.CoefficientTransfer
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TwistedSchur

/-! # The Casimir shift for test functions on a product of unitary groups -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.LinearLieGroup
open Langlands.GeneralLinear.Spherical
open scoped ContDiff

namespace Langlands.RealReductive

open UnitaryCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "val" => unitaryMatrices ι n p

private def ambientUnitaryCharacter (lam : ι → Fin n → ℤ) (M : A) : ℂ :=
  ∏ i, twistedJacobiTrudi i (fun a => lam i a - lastWeight (lam i)) (lastWeight (lam i)) M

omit [DecidableEq ι] in
private theorem contDiff_ambientUnitaryCharacter (lam : ι → Fin n → ℤ) :
    ContDiff ℝ ∞ (ambientUnitaryCharacter lam) :=
  contDiff_prod fun i _ => contDiff_twistedJacobiTrudi i _ _

omit [DecidableEq ι] in
private theorem ambientUnitaryCharacter_unitaryMatrices (lam : ι → Fin n → ℤ) (g : G) :
    ambientUnitaryCharacter lam (val g) = unitaryCharacter ι n p lam g := by
  unfold ambientUnitaryCharacter unitaryCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [twistedJacobiTrudi, Pi.mul_apply, determinantTwist_unitaryMatrices p, mul_comm,
    factorJacobiTrudi, matrixJacobiTrudi, seriesJacobiTrudi, matrixCompleteSeries_complex]
  rfl

private theorem operator_ambientUnitaryCharacter (lam : ι → Fin n → ℤ)
    (hlam : ∀ i, Antitone (lam i)) (M : A) :
    operator p (ambientUnitaryCharacter lam) M =
      (unitaryCasimirEigenvalue lam : ℂ) * ambientUnitaryCharacter lam M := by
  have hα (i : ι) (a : Fin n) : 0 ≤ lam i a - lastWeight (lam i) := by
    have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
    rw [lastWeight, dite_eq_left hn, sub_nonneg]
    exact hlam i (show a ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
      Nat.le_sub_one_of_lt a.isLt)
  unfold ambientUnitaryCharacter
  rw [operator_prod_twistedJacobiTrudi p Finset.univ _ hα]
  simp only [sub_add_cancel]
  congr 1
  simp only [unitaryCasimirEigenvalue, weightCasimir]
  push_cast
  rfl

private theorem operator_conj {H : A → ℂ} (hH : ContDiff ℝ ∞ H) (M : A) :
    operator p (fun N => starRingEnd ℂ (H N)) M = starRingEnd ℂ (operator p H M) := by
  have hD (X : A) : leftInvariantDeriv X (fun N => starRingEnd ℂ (H N)) =
      fun N => starRingEnd ℂ (leftInvariantDeriv X H N) :=
    funext fun N => leftInvariantDeriv_conj X N (hH.differentiable (by simp) N)
  have hDD (X : A) :
      leftInvariantDeriv X (leftInvariantDeriv X (fun N => starRingEnd ℂ (H N))) M =
        starRingEnd ℂ (leftInvariantDeriv X (leftInvariantDeriv X H) M) := by
    rw [hD, leftInvariantDeriv_conj X M
      ((contDiff_leftInvariantDeriv X hH).differentiable (by simp) M)]
  simp [operator, hDD, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]

private theorem integral_shift_mul (μ : Measure G) [μ.IsHaarMeasure] {F H : A → ℂ}
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport (F ∘ val)) :
    (∫ g, (F + operator p F) (val g) * H (val g) ∂μ) =
      ∫ g, F (val g) * (H + operator p H) (val g) ∂μ := by
  have hv : Continuous val := continuous_val_val _
  have hInt {U V : A → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
      (hS : HasCompactSupport (U ∘ val)) : Integrable (fun g => U (val g) * V (val g)) μ :=
    ((hU.continuous.comp hv).mul (hV.continuous.comp hv)).integrable_of_hasCompactSupport hS.mul_right
  simp only [Pi.add_apply, add_mul, mul_add]
  rw [integral_add (hInt hF hH hK)
      (hInt (contDiff_operator p hF) hH (compactSupport_operator p hF hK)),
    integral_add (hInt hF hH hK) (hInt hF (contDiff_operator p hH) hK),
    integral_operator_mul p μ hF hH hK]

omit [DecidableEq ι] in
/-- The trace Casimir gives one shift of a test function for both Haar pairings. -/
theorem unitaryCasimirShift : UnitaryCasimirShiftStatement ι n p := by
  classical
  intro μ hμ f hf
  obtain ⟨hfK, E, hE, hfe⟩ := hf
  let e := coordinates (ι := ι) (n := n)
  let F : A → ℂ := E ∘ e
  have hF : ContDiff ℝ ∞ F := hE.comp e.contDiff
  have hFval (g : G) : f g = F (val g) := hfe g
  have hK : HasCompactSupport (F ∘ val) := by
    rw [← show f = F ∘ val from funext hFval]
    exact hfK
  let F' : A → ℂ := F + operator p F
  let f' : G → ℂ := F' ∘ val
  have hF' : ContDiff ℝ ∞ F' := hF.add (contDiff_operator p hF)
  have hf' : IsTestFunction ι n p f' := by
    refine ⟨hK.add (compactSupport_operator p hF hK), F' ∘ e.symm,
      hF'.comp e.symm.contDiff, ?_⟩
    intro g
    change F' (val g) = F' (e.symm (e (val g)))
    rw [e.symm_apply_apply]
  refine ⟨f', hf', ?_, ?_⟩
  · intro lam hlam
    let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
    let H : A → ℂ := fun M => starRingEnd ℂ (ambientUnitaryCharacter lam M)
    have hC := contDiff_ambientUnitaryCharacter lam
    have hH : ContDiff ℝ ∞ H := c.contDiff.comp hC
    have hval (g : G) : H (val g) = starRingEnd ℂ (unitaryCharacter ι n p lam g) :=
      congrArg (starRingEnd ℂ) (ambientUnitaryCharacter_unitaryMatrices p lam g)
    have hEig (M : A) : operator p H M = (unitaryCasimirEigenvalue lam : ℂ) * H M := by
      change operator p (fun N => starRingEnd ℂ (ambientUnitaryCharacter lam N)) M = _
      rw [operator_conj p hC, operator_ambientUnitaryCharacter p lam hlam, map_mul]
      simp [H]
    calc
      _ = ∫ g, (F + operator p F) (val g) * H (val g) ∂μ := by simp only [f', F', hval, Function.comp_apply]
      _ = ∫ g, F (val g) * (H + operator p H) (val g) ∂μ := integral_shift_mul p μ hF hH hK
      _ = _ := by
        have he (g : G) : F (val g) * (H + operator p H) (val g) =
            (1 + (unitaryCasimirEigenvalue lam : ℂ)) *
              (f g * starRingEnd ℂ (unitaryCharacter ι n p lam g)) := by
          rw [Pi.add_apply, hEig, hval, ← hFval g]
          ring
        simp_rw [he, integral_const_mul]
  · intro φ hφ
    let H : A → ℂ := φ ∘ characteristicCoordinates
    let ψ := φ + operatorOnCoefficients φ
    have hH : ContDiff ℝ ∞ H := hφ.comp contDiff_characteristicCoordinates
    refine ⟨ψ, hφ.add (contDiff_operatorOnCoefficients hφ), ?_, ?_⟩
    · exact (tsupport_add φ _).trans
        (Set.union_subset (fun _ hx => hx) (tsupport_operatorOnCoefficients_subset φ))
    · calc
        _ = ∫ g, (F + operator p F) (val g) * H (val g) ∂μ := rfl
        _ = ∫ g, F (val g) * (H + operator p H) (val g) ∂μ := integral_shift_mul p μ hF hH hK
        _ = _ := by
          congr 1
          funext g
          rw [Pi.add_apply, ← hFval g,
            show operator p H (val g) = _ from operator_comp_characteristicCoordinates p φ hφ g]
          rfl

end Langlands.RealReductive
