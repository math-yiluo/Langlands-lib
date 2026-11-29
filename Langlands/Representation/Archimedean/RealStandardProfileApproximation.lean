import Langlands.Analysis.ProbabilityInvariantInversion
import Langlands.Representation.Archimedean.OrthogonalNormalizedPeaks
import Langlands.Representation.Archimedean.RealStandardCompactAverage
import Langlands.Representation.Archimedean.RealStandardProfileLipschitz

/-! # Polynomial approximants on the compact-finite real standard module -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean MeasureTheory
open scoped Matrix Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open OrthogonalFinitePolynomial RealPrincipalSeriesHilbert

attribute [local instance] OrthogonalFinitePolynomial.secondCountableTopology_orthogonal
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "V" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)

/-- At every integral scale `t > 0`, a compact polynomial average on the algebraic source
has image of degree at most `t^4`, preserves each fixed degree layer, and commutes with the
skew basis derivatives. The error has order `1/t` in finitely many derivative norms. -/
def RealStandardProfileApproximationStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (Γ : Finset (M n)) (C : ℝ), 0 ≤ C ∧
    ∀ (ds : List RealBlock) (t : ℕ), 0 < t →
      ∃ A : Module.End ℂ (V n ds),
        (∀ v : V n ds, compactFiniteProfile ds (A v) ∈ continuousDegree n (t ^ 4)) ∧
        (∀ (N : ℕ) (v : V n ds), compactFiniteProfile ds v ∈ continuousDegree n N →
          compactFiniteProfile ds (A v) ∈ continuousDegree n N) ∧
        (∀ X ∈ Γ, ∀ v : V n ds, A (realStandardDirection ds X v) =
          realStandardDirection ds X (A v)) ∧
        (∀ v : V n ds, ‖compactFiniteProfile ds (A v - v)‖ ≤
          (C / (t : ℝ)) * (‖compactFiniteProfile ds v‖ +
            ∑ X ∈ Γ, ‖compactFiniteProfile ds (realStandardDirection ds X v)‖))

set_option maxHeartbeats 1000000 in
theorem realStandardProfileApproximation : RealStandardProfileApproximationStatement := by
  intro n hn
  let μ := haarOrthogonal n
  let : μ.IsInvInvariant := Langlands.Analysis.probabilityInvariantInversion (O n) μ
  obtain ⟨B, hB, hpeak⟩ := orthogonalNormalizedPeaks n μ hn
  obtain ⟨Γ, C, hC, hSkew, hLip⟩ := realStandardProfileLipschitz n
  refine ⟨Γ, B * C, by positivity, fun ds t ht => ?_⟩
  obtain ⟨w, hw, hright, hError⟩ := hpeak t ht
  let A := RealStandardCompactAverage.averageMap μ ds w (1 : G n)
  let P := compactFiniteProfile (n := n) ds
  let ρ := realStandardRep n ds
  let L := leftConvolution μ w.val
  have hL (v : V n ds) : P (A v) = L (P v) := by
    apply ContinuousMap.ext
    intro x
    rw [hright, compactFiniteProfile_apply, RealStandardCompactAverage.averageMap_apply_coe]
    unfold RealStandardCompactAverage.average
    simp only [P, mul_one, compactFiniteProfile_apply, map_mul]
  have hCpt (k : O n) (v : V n ds) : A (ρ k v) = ρ k (A v) := by
    apply injective_compactFiniteProfile ds
    apply ContinuousMap.ext
    intro x
    have hp : P (ρ k v) = ⟨fun y => P v (y * k),
        (P v).continuous.comp (continuous_id.mul continuous_const)⟩ :=
      ContinuousMap.ext (fun y => compactFiniteProfile_realStandardRep ds y k v)
    change P (A (ρ k v)) x = P (ρ k (A v)) x
    rw [hL, hp, compactFiniteProfile_realStandardRep, hL,
      leftConvolution_rightTranslate]
  have hLie (X : M n) (hX : Xᵀ = -X) (v : V n ds) :
      A (realStandardDirection ds X v) = realStandardDirection ds X (A v) := by
    apply injective_compactFiniteProfile ds
    apply ContinuousMap.ext
    intro x
    let ℓ : V n ds →ₗ[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp P
    let γ := InductionStages.expCurve X hX
    have hGK := (isRealGKModule_realStandardModule n ds).2.2.1 γ X
      (InductionStages.expCurve_zero X hX) (InductionStages.hasDerivAt_expCurve X hX)
    have h₁ : HasDerivAt (fun s => ℓ (A (ρ (γ s) v)))
        (ℓ (A (realStandardDirection ds X v))) 0 := hGK v (ℓ.comp A)
    have h₂ : HasDerivAt (fun s => ℓ (A (ρ (γ s) v)))
        (ℓ (realStandardDirection ds X (A v))) 0 := by
      simp_rw [hCpt]
      exact hGK (A v) ℓ
    exact h₁.unique h₂
  refine ⟨A, fun v => ?_, fun N v hv => ?_, fun X hX v => hLie X (hSkew X hX) v, fun v => ?_⟩
  · rw [hL v]
    exact leftConvolution_mem_kernelDegree μ hw (P v)
  · rw [hL v]
    exact leftConvolution_mem_inputDegree μ w.val hv
  · let Q := ‖P v‖ + ∑ X ∈ Γ, ‖P (realStandardDirection ds X v)‖
    have hQ : 0 ≤ Q := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    change ‖P (A v - v)‖ ≤ _
    rw [map_sub, hL]
    exact (hError (P v) (C * Q) (mul_nonneg hC.le hQ) (hLip ds v)).trans_eq (by
      change B / (t : ℝ) * (C * Q) = (B * C / (t : ℝ)) * Q
      ring)

end Langlands.Archimedean
