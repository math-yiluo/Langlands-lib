import Langlands.Stabilization.Local.WeightedReal.RefinementTwist
import Langlands.Representation.RealReductive.InductionCompactPicture
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Analysis.ScaledPlaneWaveAction
import Langlands.Analysis.OperatorTraceIsometry

/-! # Height characters and twists of normalized induction -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Shift of the inducing parameter by a height covector in radians,
with transport of the twisted action and the trace with a common weight. -/
def InductionShiftStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν η : P.ComplexDual)
    {B : Type z} [NormedAddCommGroup B] [NormedSpace ℝ B] (H : G → B),
    (∀ g h, H (g * h) = H g + H h) → (∀ g ∈ R.zeroGroup, H g = 0) →
    ∀ ξ : B →L[ℝ] ℝ, (∀ t, η t = ν t + Complex.I * (ξ (H (P.splitPartExp t)) : ℂ)) →
    let π := P.normalizedInduction σ ν
    let ρ := P.normalizedInduction σ η
    let e : π.Space ≃ₗᵢ[ℂ] ρ.Space :=
      LinearIsometryEquiv.ofEq _ _ (P.normalizedInductionSpace_eq σ ν η)
    (∀ g v, ρ.action g (e v) = planeWave ξ (H g) • e (π.action g v)) ∧
    ∀ (θ : G ≃ₜ* G) (χ : G →* ℂ) (U : σ.Space →L[ℂ] σ.Space)
      (T : π.Space →L[ℂ] π.Space) (S : ρ.Space →L[ℂ] ρ.Space),
      (∀ k : R.maximalCompact, θ.symm k ∈ R.maximalCompact) →
      TransformsSections P σ ν θ χ U T → TransformsSections P σ η θ χ U S →
      (∀ v, e (T v) = S (e v)) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
        letI := moduleNormedRing 𝔸
        letI := moduleNormedAlgebra 𝔸
        letI := R.expChartedSpace
        ∀ (c : ℂ) (f g : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G),
        (∀ x, g.val x = c * planeWave ξ (H x) * f.val x) →
        let A := (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action μ g).comp T
        let F := (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) ρ.action ρ.continuous_action μ f).comp S
        (∀ v, e (A v) = c • F (e v)) ∧
        ∀ (D : Submodule ℂ ρ.Space) (W : D →ₗ[ℂ] ρ.Space) (Z : ρ.Space →L[ℂ] ρ.Space),
          IsTraceClass Z → (∀ v, ∃ h : F v ∈ D, W ⟨F v, h⟩ = Z v) →
          ∃ Y : π.Space →L[ℂ] π.Space, IsTraceClass Y ∧ operatorTrace Y = c * operatorTrace Z ∧
            ∀ v, ∃ h : e (A v) ∈ D, W ⟨e (A v), h⟩ = e (Y v)

end Langlands.Stabilization.Local.WeightedReal
