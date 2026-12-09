import Langlands.Representation.Archimedean.CoverOppositeMatrixCoefficient
import Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

/-!
# Modular form of the opposite-chart matrix coefficient

For a minimal parabolic pair on a finite central cover, the modular
measure on the opposite chart allows the split dilation to be transferred
from the localized seed to the compact test.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure
open scoped ENNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "κ" => P.coverCompactCoordinate p hp hP
local notation "X" => P.coverSplitCoordinate p hp hP
local notation "n" => fun Y : W => R.coverExp p (Y : R.lieAlgebra)
local notation "c" => fun Y : W => κ (n Y)
local notation "d" => P.coverOppositeChartDensity p hp hP
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP

variable [LocallyCompactSpace (P.coverContractingParabolic p)]

local notation "ℓm" => P.coverSplitLogModularCharacter p hp

/-- The test parameter absorbs the inverse modular density in the
opposite logarithmic coordinates. -/
def coverOppositeTestParameter (ν : P.ComplexDual) : P.ComplexDual :=
  P.normalizedSplitParameter ν - ParabolicPair.ComplexDual.ofReal (P := P) (ℓm).toLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ν : P.ComplexDual)

local notation "ℓ" => P.normalizedSplitParameter ν
local notation "τ" => P.coverOppositeTestParameter p hp ν

/-- The determinant-localized compact seed multiplied by the inverse
normalized split character on the opposite cell. -/
def coverOppositeMatrixSeed (seed : C(K, V)) (N : ℕ) (Y : W) : V :=
  Complex.exp (-(ℓ (X (n Y)))) • ((ω Y : ℂ) ^ N • seed (c Y))

/-- The compact test multiplied by the conjugate split factor appropriate
to the Hermitian pairing with the modular-coordinate seed. -/
def coverOppositeMatrixTest (v : C(K, V)) (Y : W) : V :=
  star (Complex.exp (τ (X (n Y)))) • v (c Y)

variable [LocallyCompactSpace E]

/-- The positive multiplier for the pushforward of the modular chart
measure by opposite logarithmic dilation. -/
def coverOppositeDilationMeasureFactor (s : ℝ) : ℝ≥0∞ :=
  let a := P.coverRegularSplit p hp s
  (modularCharacter (a : E)⁻¹ : ℝ≥0∞) / (modularCharacter a⁻¹ : ℝ≥0∞)

theorem coverOppositeDilationMeasureFactor_toReal_pos (s : ℝ) :
    0 < (P.coverOppositeDilationMeasureFactor p hp s).toReal := by
  rw [coverOppositeDilationMeasureFactor, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
  exact div_pos (modularCharacterFun_pos _) (modularCharacterFun_pos _)

/-- The scalar removed from the split-translated compact matrix coefficient
when the dilation is transferred to the test. -/
def coverSplitMatrixCoefficientScale (s : ℝ) : ℂ :=
  Complex.exp (ℓ (s • P.regularElement)) *
    ((P.coverOppositeDilationMeasureFactor p hp s).toReal : ℂ)⁻¹

theorem coverSplitMatrixCoefficientScale_ne_zero (s : ℝ) :
    P.coverSplitMatrixCoefficientScale p hp ν s ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (P.coverOppositeDilationMeasureFactor_toReal_pos p hp s).ne'))

variable [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (R.coverMaximalCompact p)) [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]

local notation "λchart" => P.coverOppositeChartMeasure p hp hP μ
local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ
local notation "δ" => P.coverOppositeDilationMeasureFactor p hp

variable {σ : P.coverM p →* (V →L[ℂ] V)}
  (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)
  (F : P.inducedSmooth p σ ν) (v : C(R.coverMaximalCompact p, V))
  (hv : ∀ (k : R.coverMaximalCompact p) (m : P.coverM p),
    v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) m) =
      σ m⁻¹ (v k))

include η hσ hv in
/-- In the modular chart integral for the localized compact coefficient,
the dilation acts on the test and the seed uses the original logarithm. -/
theorem coverSplitMatrixCoefficient_localized_modular (hr : P.IsAmbientRegular) (s : ℝ)
    (seed : C(K, V)) {N : ℕ} (hN : N ≠ 0)
    (hF : ∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) :
    P.coverSplitMatrixCoefficient p μ F v s = P.coverSplitMatrixCoefficientScale p hp ν s *
      ∫ Y : W, inner ℂ
        (P.coverOppositeMatrixTest p hp hP ν v (P.oppositeDilation s Y))
        (P.coverOppositeMatrixSeed p hp hP ν seed N Y) ∂Λ := by
  let D := P.oppositeDilation s
  let f (Z : W) := Complex.exp (ℓ (X (n Z)) - ℓ (X (n (D.symm Z)))) *
    (ω (D.symm Z) : ℂ) ^ N * inner ℂ (v (c Z)) (seed (c (D.symm Z)))
  let g (Z : W) := inner ℂ (P.coverOppositeMatrixTest p hp hP ν v Z)
    (P.coverOppositeMatrixSeed p hp hP ν seed N (D.symm Z))
  have hd : Measurable d := (P.continuous_coverOppositeChartDensity p hp hP).measurable
  have hchart : (Λ).withDensity (fun Z => (d Z)⁻¹) = λchart :=
    withDensity_inv_same hd (ae_of_all _ (P.coverOppositeChartDensity_ne_zero p hp hP))
      (ae_of_all _ (P.coverOppositeChartDensity_ne_top p hp hP))
  have hchartInt : (∫ Z, f Z ∂λchart) = ∫ Z, g Z ∂Λ := by
    calc
      _ = ∫ Z, f Z ∂(Λ).withDensity (fun Z => (d Z)⁻¹) := by rw [hchart]
      _ = ∫ Z, (d Z)⁻¹.toReal • f Z ∂Λ :=
        integral_withDensity_eq_integral_toReal_smul hd.inv
          (ae_of_all _ fun Z => (ENNReal.inv_ne_top.mpr
            (P.coverOppositeChartDensity_ne_zero p hp hP Z)).lt_top) f
      _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun Z => ?_)
        have hchar :
            Complex.exp (-((ℓm (X (n Z)) : ℝ) : ℂ)) *
                Complex.exp (ℓ (X (n Z)) - ℓ (X (n (D.symm Z)))) =
              Complex.exp (τ (X (n Z))) * Complex.exp (-(ℓ (X (n (D.symm Z))))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          change _ = ℓ (X (n Z)) - ((ℓm (X (n Z)) : ℝ) : ℂ) - ℓ (X (n (D.symm Z)))
          abel
        change ((d Z)⁻¹).toReal • f Z = g Z
        rw [P.coverOppositeChartDensity_eq_exp p hp hP]
        simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          ← Real.exp_neg, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg, f, g,
          coverOppositeMatrixTest, coverOppositeMatrixSeed, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_star, ← mul_assoc, hchar]
        ac_rfl
  have hmap : (∫ Y, g (D Y) ∂Λ) = (δ s).toReal • ∫ Z, g Z ∂Λ := by
    have hD : MeasurableEmbedding D := D.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [← hD.integral_map, P.map_oppositeDilation_coverOppositeModularMeasure p hp hP μ s]
    exact integral_smul_measure g (δ s)
  let : CompactSpace K :=
    isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)
  rw [P.coverSplitMatrixCoefficient_localized p hp hP μ η hσ F v hv hr s seed hN hF]
  change Complex.exp (ℓ (s • P.regularElement)) * (∫ Z, f Z ∂λchart) = _
  rw [hchartInt, coverSplitMatrixCoefficientScale, mul_assoc]
  congr 1
  have hD : (∫ Y, inner ℂ (P.coverOppositeMatrixTest p hp hP ν v (D Y))
      (P.coverOppositeMatrixSeed p hp hP ν seed N Y) ∂Λ) = ∫ Y, g (D Y) ∂Λ := by
    simp only [g, LinearEquiv.symm_apply_apply]
  rw [hD, hmap, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (P.coverOppositeDilationMeasureFactor_toReal_pos p hp s).ne'), one_mul]

end Langlands.RealReductive.ParabolicPair
