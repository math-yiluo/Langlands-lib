import Langlands.Stabilization.Local.WeightedReal.SobolevWeight
import Langlands.Stabilization.Local.WeightedReal.CentralDecay

/-! # Rapid decay of twisted traces under finite-vector bounds -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Algebra.HarishChandra Langlands.RealReductive Langlands.Endoscopy
open Langlands.Endoscopy.Archimedean Langlands.LinearLieGroup
open scoped ContDiff Manifold NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w r

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace of a twisted integrated operator followed by a weight on a subspace. -/
def IsWeightedTraceValue {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : Submodule ℂ H) (W : D →ₗ[ℂ] H) (U : H →L[ℂ] H) (c : ℂ) : Prop :=
  ∃ Y : H →L[ℂ] H, IsTraceClass Y ∧ operatorTrace Y = c ∧
    ∀ y, ∃ h : U y ∈ D, W ⟨U y, h⟩ = Y y

/-- Polynomial control on finite vectors and spectral continuity on compact-finite
tests suffice for rapid estimates of the smooth twisted traces and their height coefficients. -/
def WeightedDecayStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w)
    (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] (ι : Type*) : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X) (ω₀ : G →* ℂ) (δ : X)
    (μ : Measure G) [μ.IsHaarMeasure] (σ : ι → A → OmegaRepresentation.{v,w,r} B ω₀),
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.t2Space
    letI := R.secondCountableTopology
    letI := testTopology R.lieAlgebra G
    let T := ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G
    let K := R.maximalCompact
    let L := compactFiniteTests R.lieAlgebra (fun (k : K) (g : G) => (k : G)⁻¹ * g)
    let π := fun τ v => (σ τ v).ordinary
    let U := fun τ v f => (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra)
      (π τ v).action (π τ v).continuous_action μ f).comp ((σ τ v).op δ)
    ∀ (D : ∀ τ v, Submodule ℂ (π τ v).Space) (W : ∀ τ v, D τ v →ₗ[ℂ] (π τ v).Space)
      (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (C M : ι → A → ℝ),
      (∀ τ v, (π τ v).IsUnitary) → (∀ τ v, IsAdmissibleLC (π τ v).action K) →
      (∀ τ v, HasKTypeMultiplicityBound R (π τ v) (C τ v)) →
      (∀ τ v, 0 ≤ M τ v) → (∀ τ v, IsClosedWeight (D τ v) (W τ v)) →
      (∀ τ v, FiniteSobolevBound R (π τ v) (D τ v) (W τ v) z (M τ v)) →
      (∀ τ (f : L), ∃ j : A → ℂ, Continuous j ∧
        ∀ v, IsWeightedTraceValue (D τ v) (W τ v) (U τ v f.val) (j v)) →
    ∀ (H : LieSubalgebra ℂ R.complexLieAlgebra), IsSplitCartan H →
    ∀ (q : Seminorm ℂ (H →ₗ[ℂ] ℂ)) (Λ : ι → A → H →ₗ[ℂ] ℂ)
      (χ : ι → A → R.envelopingCenter →ₐ[ℂ] ℂ),
      (∀ τ v, HasSpecifiedInfinitesimalCharacter R
        (harishChandraLieAction R (π τ v).toFrechet) (χ τ v)) →
      (∀ τ v, IsHarishChandraParameter H (Λ τ v) (χ τ v)) →
    ∀ (m : ι → ℝ≥0) (b : ℝ), 0 < b →
      (∀ τ v, 1 + (m τ : ℝ) + ‖v‖ ≤ b * (1 + q (Λ τ v))) →
      (∃ (d : ℕ) (p : ℝ), ∀ τ v, ‖(σ τ v).op δ‖ * M τ v * max (C τ v) 0 ≤
        p * (1 + (m τ : ℝ) + ‖v‖) ^ d) →
    ∃ J : ι → A → T →ₗ[ℂ] ℂ,
      (∀ τ v f, IsWeightedTraceValue (D τ v) (W τ v) (U τ v f) (J τ v f)) ∧
      (∀ τ v, Continuous (J τ v)) ∧ (∀ τ f, Continuous (fun v => J τ v f)) ∧
        let F := fun τ f v => J τ v f
        (∀ N : ℕ, ∃ α : Seminorm ℂ T, Continuous α ∧ ∀ τ f v,
          ‖F τ f v‖ * (1 + (m τ : ℝ)) ^ N * (1 + ‖v‖) ^ N ≤ α f) ∧
        (∀ τ f, Integrable (F τ f)) ∧
        (∀ N : ℕ, ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ τ f,
          (∫ v, ‖F τ f v‖) * (1 + (m τ : ℝ)) ^ N ≤ β f ∧
          ∀ X, ‖heightCoefficient (F τ f) X‖ * (1 + (m τ : ℝ)) ^ N ≤ β f) ∧
        ∀ τ X, Continuous (fun f => heightCoefficient (F τ f) X)

end Langlands.Stabilization.Local.WeightedReal
