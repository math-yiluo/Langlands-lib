import Langlands.Global.AdelicLocalFinitenessCenterStability
import Langlands.Global.AdelicLeviCenterTransferReduction
import Langlands.Global.AdelicRepresentationHeightPropernessProof

/-! # Uniform derivative growth for compact families of infinite right translates -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global InfiniteAdelicGroupPoints Langlands.GroupScheme Langlands.Geometry.Manifold

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "E" => smoothModel F d
local notation "H" => InfiniteAdelicGroupPoints F G
local notation "I" => 𝓘(ℝ, E)
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Ad" => adelicEnvelopingConjugation F G hsmooth

open RepresentationGrowth in
set_option maxHeartbeats 2700000 in
/-- A shared height exponent for enveloping derivatives also bounds each derivative
of a compact family of infinite right translates, with a uniform constant. -/
theorem exists_uniformGrowth_plotSmoothRightTranslation
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    {N : ℕ} (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    (f : FiniteAdelicGroupPoints F G → InfinitePlotSmoothFunctions F G)
    (r : ℝ) (hr : 0 ≤ r)
    (hgrowth : ∀ a : U, ∃ M : ℝ, 0 ≤ M ∧ ∀ b x,
      ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a (f b)).val x‖ ≤
        M * adelicHeight F G ρ (AdelicGroupPoints.pair F G x b) ^ r)
    (a : U) {C : Set H} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g ∈ C, ∀ b x,
      ‖(plotSmoothEnvelopingAction F G hsmooth hcalc a
        (plotSmoothRightTranslation g (f b))).val x‖ ≤
          B * adelicHeight F G ρ (AdelicGroupPoints.pair F G x b) ^ r := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let L := plotSmoothEnvelopingAction F G hsmooth hcalc
  let Hgt := adelicHeight F G ρ
  obtain ⟨J, hJ, c, u, hc, hcu⟩ := adelicEnvelopingConjugation_expansion F G hsmooth a
  let := hJ
  choose M hM hMb using fun j => hgrowth (u j)
  have hCoeff (j : J) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g ∈ C, ‖c j g⁻¹‖ ≤ K := by
    obtain ⟨K, hK⟩ := (hC.image ((hc j).comp continuous_inv).norm).bddAbove
    exact ⟨max K 0, le_max_right _ _, fun g hg => (hK ⟨g, hg, rfl⟩).trans (le_max_left _ _)⟩
  choose K hK hKb using hCoeff
  obtain ⟨A, hA⟩ := (hC.image ((continuous_adelicHeight F G ρ hN).comp
    (AdelicGroupPoints.ofInfinite F G).continuous)).bddAbove
  let A₁ := max A 1
  let B := (∑ j, K j * M j) * A₁ ^ r
  have hA₁ : 0 ≤ A₁ := zero_le_one.trans (le_max_right _ _)
  refine ⟨B, mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hK j) (hM j))
    (Real.rpow_nonneg hA₁ _), fun g hg b x => ?_⟩
  have hCov := plotSmoothRightTranslation_envelopingAction hsmooth hcalc g (Ad g⁻¹ a)
  rw [adelicEnvelopingConjugation_apply_inv F G hsmooth] at hCov
  have hValue := congrArg (fun l : InfinitePlotSmoothFunctions F G →ₗ[ℂ]
    InfinitePlotSmoothFunctions F G => (l (f b)).val x) hCov
  change (L (Ad g⁻¹ a) (f b)).val (x * g) =
    (L a (plotSmoothRightTranslation g (f b))).val x at hValue
  rw [← hValue, hcu]
  let ev : U →ₗ[ℂ] ℂ :=
    (LinearMap.proj (x * g)).comp ((InfinitePlotSmoothFunctions F G).subtype.comp
      ((LinearMap.applyₗ (f b)).comp L.toLinearMap))
  change ‖ev (∑ j, c j g⁻¹ • u j)‖ ≤ _
  rw [map_sum]
  have hPair : AdelicGroupPoints.pair F G (x * g) b =
      AdelicGroupPoints.pair F G x b * AdelicGroupPoints.ofInfinite F G g := by
    rw [AdelicGroupPoints.ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  have hX : 0 ≤ Hgt (AdelicGroupPoints.pair F G x b) :=
    zero_le_one.trans (one_le_adelicHeight F G ρ hN _)
  have hHeight :
      Hgt (AdelicGroupPoints.pair F G (x * g) b) ≤ Hgt (AdelicGroupPoints.pair F G x b) * A₁ := by
    rw [hPair]
    exact (adelicHeight_mul_le F G ρ hN _ _).trans
      (mul_le_mul_of_nonneg_left ((hA ⟨g, hg, rfl⟩).trans (le_max_left _ _)) hX)
  calc
    _ ≤ ∑ j, ‖ev (c j g⁻¹ • u j)‖ := norm_sum_le _ _
    _ = ∑ j, ‖c j g⁻¹‖ * ‖ev (u j)‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact norm_smul _ _
    _ ≤ ∑ j, K j * (M j * Hgt (AdelicGroupPoints.pair F G (x * g) b) ^ r) := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul (hKb j g hg) (hMb j b (x * g)) (norm_nonneg _) (hK j)
    _ = (∑ j, K j * M j) * Hgt (AdelicGroupPoints.pair F G (x * g) b) ^ r := by
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ ≤ (∑ j, K j * M j) * (Hgt (AdelicGroupPoints.pair F G x b) * A₁) ^ r :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (one_le_adelicHeight F G ρ hN _)) hHeight hr)
        (Finset.sum_nonneg fun j _ => mul_nonneg (hK j) (hM j))
    _ = B * Hgt (AdelicGroupPoints.pair F G x b) ^ r := by
      rw [Real.mul_rpow hX hA₁]
      unfold B
      ring

end Langlands.Automorphic.GroupSchemeFunctions
