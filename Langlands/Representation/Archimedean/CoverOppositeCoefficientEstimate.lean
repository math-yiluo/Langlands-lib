import Langlands.Representation.Archimedean.CoverOppositeLocalization
import Langlands.Representation.Archimedean.CoverOppositeModularCoefficient

/-!
# First-moment estimate for split-translated compact coefficients

The modular formula places the opposite dilation on the test. Its error from
evaluation at zero is bounded by the exponential contraction rate times a
polynomial moment of the localized seed.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "L" => P.splitPart →L[ℝ] ℂ
local notation "ω" => P.coverOppositeCoordinateWeight p hp hP
local notation "X" => fun Y : W =>
  P.coverSplitCoordinate p hp hP (R.coverExp p (Y : R.lieAlgebra))

/-- View a parameter in the complex-valued dual of the split component as a
continuous real-linear map. -/
def complexDualToRealCLM : P.ComplexDual →ₗ[ℝ] L where
  toFun ν := (show P.splitPart →ₗ[ℝ] ℂ from ν).toContinuousLinearMap
  map_add' ν ν' := by ext Y; rfl
  map_smul' z ν := by ext Y; rfl

theorem continuous_complexDualToRealCLM : Continuous (P.complexDualToRealCLM) := by
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  let : FiniteDimensional ℝ P.ComplexDual := FiniteDimensional.trans ℝ ℂ P.ComplexDual
  exact (P.complexDualToRealCLM).continuous_of_finiteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ν : P.ComplexDual)

/-- The seed in the modular coefficient formula is the twisted section at the
negative normalized parameter, multiplied by the determinant power. -/
theorem coverOppositeMatrixSeed_eq_twisted (seed : C(K, V)) (N : ℕ) (Y : W) :
    P.coverOppositeMatrixSeed p hp hP ν seed N Y =
      ω Y ^ N • P.coverOppositeTwistedSection p hp hP seed
        (-P.complexDualToRealCLM (P.normalizedSplitParameter ν)) Y := by
  simp only [coverOppositeMatrixSeed, coverOppositeTwistedSection, coverOppositeParameterFactor,
    _root_.neg_apply]
  have hscalar (r : ℝ) (x : V) : r • x = (r : ℂ) • x :=
    @RCLike.real_smul_eq_coe_smul ℂ V _ _ _ _ _ r x
  rw [hscalar, Complex.ofReal_pow]
  exact smul_comm (Complex.exp (-(P.normalizedSplitParameter ν (X Y)))) ((ω Y : ℂ) ^ N) _

variable [LocallyCompactSpace (P.coverContractingParabolic p)]

/-- The test in the modular coefficient formula is the twisted section at the
conjugate of the shifted parameter. -/
theorem coverOppositeMatrixTest_eq_twisted (v : C(K, V)) (Y : W) :
    P.coverOppositeMatrixTest p hp hP ν v Y =
      P.coverOppositeTwistedSection p hp hP v (Complex.conjCLE.toContinuousLinearMap.comp
        (P.complexDualToRealCLM (P.coverOppositeTestParameter p hp ν))) Y := by
  unfold coverOppositeMatrixTest coverOppositeTwistedSection coverOppositeParameterFactor
  change starRingEnd ℂ (Complex.exp (P.coverOppositeTestParameter p hp ν (X Y))) • _ =
    Complex.exp (starRingEnd ℂ (P.coverOppositeTestParameter p hp ν (X Y))) • _
  rw [Complex.exp_conj]

theorem continuous_coverOppositeMatrixTest (v : C(K, V)) :
    Continuous (P.coverOppositeMatrixTest p hp hP ν v) := by
  rw [funext (P.coverOppositeMatrixTest_eq_twisted p hp hP ν v)]
  exact (P.continuous_coverOppositeTwistedSection p hp hP v).comp
    (continuous_id.prodMk continuous_const)

@[simp] theorem coverOppositeMatrixTest_zero (v : C(K, V)) :
    P.coverOppositeMatrixTest p hp hP ν v 0 = v 1 := by
  rw [P.coverOppositeMatrixTest_eq_twisted, P.coverOppositeTwistedSection_zero]

variable [CompleteSpace V]
  [MeasurableSpace P.oppositePair.nilradicalLieSpace] [BorelSpace P.oppositePair.nilradicalLieSpace]

omit [LocallyCompactSpace (P.coverContractingParabolic p)] in
/-- Replacing a dilated test by its value at zero in a Hermitian coefficient
costs at most the contraction rate times a polynomial first moment. -/
theorem exists_norm_integral_inner_oppositeDilation_sub_le :
    ∃ B ≥ (1 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ), 0 ≤ s → ∀ (m : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (ψ f : W → V) (μ : Measure W), Continuous ψ →
        Integrable f μ →
        Integrable (fun Y : W => (1 + ‖Y‖) ^ (m + 1) * ‖f Y‖) μ →
        (∀ Y, ‖ψ Y - ψ 0‖ ≤ A * ‖Y‖ * (1 + ‖Y‖) ^ m) →
        Integrable (fun Y : W => inner ℂ (ψ (P.oppositeDilation s Y)) (f Y)) μ ∧
        ‖(∫ Y, inner ℂ (ψ (P.oppositeDilation s Y)) (f Y) ∂μ) -
          inner ℂ (ψ 0) (∫ Y, f Y ∂μ)‖ ≤
          B ^ (m + 1) * Real.exp (-s * δ) * A * ∫ Y, (1 + ‖Y‖) ^ (m + 1) * ‖f Y‖ ∂μ := by
  obtain ⟨C, hC, δ, hδ, hD⟩ := P.exists_norm_oppositeDilation_le
  let B := max 1 C
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hB, δ, hδ, fun s hs m A hA ψ f μ hψ hf hMoment hTest => ?_⟩
  let D := P.oppositeDilation s
  let M (Y : W) := (1 + ‖Y‖) ^ (m + 1) * ‖f Y‖
  let a := B ^ (m + 1) * Real.exp (-s * δ) * A
  let e (Y : W) := inner ℂ (ψ (D Y) - ψ 0) (f Y)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hCon (Y : W) : ‖D Y‖ ≤ B * Real.exp (-s * δ) * ‖Y‖ :=
    (hD s hs Y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))
  have he (Y : W) : ‖e Y‖ ≤ a * M Y := by
    have hExp : Real.exp (-s * δ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simpa only [neg_mul, neg_nonpos] using mul_nonneg hs hδ.le)
    have hSmall : ‖D Y‖ ≤ B * ‖Y‖ := (hCon Y).trans <|
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB₀ hExp) (norm_nonneg _)
    have hPoly : (1 + ‖D Y‖) ^ m ≤ (B * (1 + ‖Y‖)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_add, mul_one]
      exact add_le_add hB hSmall
    have hPoint := mul_le_mul
      (mul_le_mul_of_nonneg_left (hCon Y) hA) hPoly (by positivity) (by positivity)
    calc
      ‖e Y‖ ≤ ‖ψ (D Y) - ψ 0‖ * ‖f Y‖ := norm_inner_le_norm _ _
      _ ≤ (A * ‖D Y‖ * (1 + ‖D Y‖) ^ m) * ‖f Y‖ :=
        mul_le_mul_of_nonneg_right (hTest (D Y)) (norm_nonneg _)
      _ ≤ (A * (B * Real.exp (-s * δ) * ‖Y‖) * (B * (1 + ‖Y‖)) ^ m) * ‖f Y‖ :=
        mul_le_mul_of_nonneg_right hPoint (norm_nonneg _)
      _ = a * (1 + ‖Y‖) ^ m * ‖f Y‖ * ‖Y‖ := by
        dsimp [a]
        rw [mul_pow, pow_succ B]
        ring
      _ ≤ a * (1 + ‖Y‖) ^ m * ‖f Y‖ * (1 + ‖Y‖) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = a * M Y := by
        dsimp [M]
        rw [pow_succ]
        ring
  have hDcont := D.toLinearMap.continuous_of_finiteDimensional
  have hmeas : AEStronglyMeasurable e μ :=
    (continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable
      ((((hψ.comp hDcont).sub continuous_const).stronglyMeasurable.aestronglyMeasurable).prodMk
        hf.aestronglyMeasurable)
  have heInt := (hMoment.const_mul a).mono' hmeas (Filter.Eventually.of_forall he)
  let ℓ := innerSL ℂ (ψ 0)
  have hℓInt := ℓ.integrable_comp hf
  have hInt : Integrable (fun Y : W => inner ℂ (ψ (D Y)) (f Y)) μ := by
    refine (heInt.add hℓInt).congr (Filter.Eventually.of_forall fun Y => ?_)
    simp only [e, ℓ, Pi.add_apply, innerSL_apply_apply, inner_sub_left, sub_add_cancel]
  refine ⟨hInt, ?_⟩
  change ‖(∫ Y, inner ℂ (ψ (D Y)) (f Y) ∂μ) - ℓ (∫ Y, f Y ∂μ)‖ ≤ _
  rw [← ℓ.integral_comp_comm hf, ← integral_sub hInt hℓInt]
  simp only [ℓ, innerSL_apply_apply, ← inner_sub_left]
  simpa only [integral_const_mul] using
    norm_integral_le_of_norm_le (hMoment.const_mul a) (Filter.Eventually.of_forall he)

variable [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (R.coverMaximalCompact p)) [IsHaarMeasure μ] [Measure.IsMulRightInvariant μ]
  [MeasurableSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [BorelSpace ((P.coverM p).comap (R.coverMaximalCompact p).subtype)]
  [MeasurableSpace (P.CoverCompactQuotient p)] [BorelSpace (P.CoverCompactQuotient p)]
  (η : Measure ((P.coverM p).comap (R.coverMaximalCompact p).subtype))
  [IsProbabilityMeasure η] [Measure.IsMulLeftInvariant η]
  {σ : P.coverM p →* (V →L[ℂ] V)}
  (hσ : ∀ (m : P.coverM p) (w : V), ‖σ m w‖ = ‖w‖)

local notation "Λ" => P.coverOppositeModularMeasure p hp hP μ
local notation "ψ" => P.coverOppositeMatrixTest p hp hP ν
local notation "w" => P.coverOppositeMatrixSeed p hp hP ν
local notation "b" => P.coverSplitMatrixCoefficientScale p hp ν

include η hσ in
/-- The normalized split-translated coefficient differs from the identity test
paired with the seed integral by an exponentially decaying error. -/
theorem exists_coverSplitMatrixCoefficient_localized_error :
    ∃ B ≥ (1 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ), 0 ≤ s → ∀ (m : ℕ) (A : ℝ), 0 ≤ A →
      ∀ (F : P.inducedSmooth p σ ν) (seed v : C(K, V)) (N : ℕ),
        P.IsAmbientRegular → N ≠ 0 →
        (∀ k : K, F.val (k : E) = coverLocalizedCompactSection p P hp seed N k) →
        (∀ (k : K) (u : P.coverM p),
          v (k * Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP) u) =
            σ u⁻¹ (v k)) →
        Integrable (w seed N) Λ →
        Integrable (fun Y : W => (1 + ‖Y‖) ^ (m + 1) * ‖w seed N Y‖) Λ →
        (∀ Y : W, ‖ψ v Y - v 1‖ ≤ A * ‖Y‖ * (1 + ‖Y‖) ^ m) →
        ‖(b s)⁻¹ * P.coverSplitMatrixCoefficient p μ F v s -
          inner ℂ (v 1) (∫ Y, w seed N Y ∂Λ)‖ ≤
          B ^ (m + 1) * Real.exp (-s * δ) * A *
            ∫ Y : W, (1 + ‖Y‖) ^ (m + 1) * ‖w seed N Y‖ ∂Λ := by
  obtain ⟨B, hB, δ, hδ, hEst⟩ := P.exists_norm_integral_inner_oppositeDilation_sub_le (V := V)
  refine ⟨B, hB, δ, hδ, fun s hs m A hA F seed v N hr hN hF hv hw hMoment hψ => ?_⟩
  have h := (hEst s hs m A hA (ψ v) (w seed N) Λ
    (P.continuous_coverOppositeMatrixTest p hp hP ν v) hw hMoment
    (by simpa only [P.coverOppositeMatrixTest_zero p hp hP ν v] using hψ)).2
  rw [P.coverSplitMatrixCoefficient_localized_modular p hp hP ν μ η hσ F v hv hr s seed hN hF,
    ← mul_assoc, inv_mul_cancel₀ (P.coverSplitMatrixCoefficientScale_ne_zero p hp ν s), one_mul]
  simpa only [P.coverOppositeMatrixTest_zero p hp hP ν v] using h

end Langlands.RealReductive.ParabolicPair
