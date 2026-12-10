import Langlands.Representation.Archimedean.CoverMinimalSchwartzSmoothing
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitBounds

/-! # Uniform derivative bounds for the smoothing family -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped CompactlySupported

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  [T2Space E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

variable [CompactSpace (R.coverMaximalCompact p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (η : Measure (R.coverMaximalCompact p)) [IsFiniteMeasure η] (ψ : C(R.coverMaximalCompact p, ℂ))
  (b : C_c(E, ℂ))

local notation "D" => compactLeftConvolution (E := V) η ψ
local notation "F" => LinearMap.range (ContinuousLinearMap.toLinearMap D)

variable [LocallyCompactSpace E] [SecondCountableTopology E]
  [FiniteDimensional ℂ
    (LinearMap.range (ContinuousLinearMap.toLinearMap (compactLeftConvolution (E := V) η ψ)))]

local notation "T" => P.coverMinimalCompressedAction p hp hP D μ (b : C(E, ℂ)) b.hasCompactSupport
local notation "L" => fun ν : P.ComplexDual => ContinuousLinearMap.toLinearMap (T ν)
local notation "B" => coverCompactAveragedTest p hp η ψ b
local notation "S" => CoverSchwartzSpace R p μ

/-- On a compact subset of its invertibility locus, the smoothing family
has uniformly bounded mixed orbit words and weighted `L¹` coordinates. -/
theorem coverSchwartzFamilyBoundedOn_coverMinimalSchwartzSmoothingTest
    (hB : (B : E → ℂ) ∈ S) {Q : Set P.ComplexDual} (hQ : IsCompact Q)
    (hUnit : ∀ ν ∈ Q, IsUnit (L ν)) :
    CoverSchwartzFamilyBoundedOn R p μ
      (P.coverMinimalSchwartzSmoothingTest p hp hP μ (V := V) η ψ b hB) Q := by
  intro w m
  let t := Finset.range (Module.finrank ℂ F)
  let coeff (j : ℕ) (ν : P.ComplexDual) := cayleyHamiltonPositivePowerCoefficient (L ν) j
  have hCoeff (j : ℕ) : ContinuousOn (fun ν => ‖coeff j ν‖) Q :=
    ((P.differentiableOn_coverMinimalSmoothingCoefficient p hp hP μ η ψ b j).continuousOn.mono
      hUnit).norm
  choose M hM using fun j => hQ.bddAbove_image (hCoeff j)
  let A := ∑ j ∈ t, max 0 (M j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let f := coverMinimalSchwartzSmoothingPower p hp μ η ψ b hB
  obtain ⟨C, hC, hBound⟩ := exists_coverSchwartzCompactCombination_bounds R p μ hp t f
    (hasCompactSupport_coverMinimalSchwartzSmoothingPower p hp μ η ψ b hB) w m
  refine ⟨C * A, mul_nonneg hC hA, fun ν hν => ?_⟩
  rw [P.coverMinimalSchwartzSmoothingTest_eq_sum p hp hP μ η ψ b hB ν]
  exact hBound (fun j => coeff j ν) fun j hj =>
    ((hM j ⟨ν, hν, rfl⟩).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (f := fun i => max 0 (M i)) (fun _ _ => le_max_left _ _) hj)

end Langlands.RealReductive.ParabolicPair
