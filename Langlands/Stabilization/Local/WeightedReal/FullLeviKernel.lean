import Langlands.Stabilization.Local.WeightedReal.TwistedLeviKernel
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.SplitAverageTraceStatement
import Langlands.Representation.Archimedean.HarishChandraIntegratedSmoothVectors

/-! # Compact kernel for smooth twisted tests on the full real group -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- The full twisted operator and its continuous kernel, with both Haar factors
and the smooth test on the zero Levi giving its integrated diagonal. -/
def FullLeviKernelStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X)
    (ψ : G →* ℂ) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space),
    σ.IsUnitary → UnitaryCharacter ψ → CompatibleInductionTwist P σ ν (B.continuousAd hB δ) ψ U →
    R.IsInnerType →
    ∀ [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace R.splitComponent] [BorelSpace R.splitComponent]
      [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
      [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
      [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
      [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
      (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
      (μN : Measure P.nilradicalSubgroup) (μ : Measure R.zeroGroup)
      [μM.IsHaarMeasure] [μA.IsHaarMeasure] [μN.IsHaarMeasure] [μ.IsHaarMeasure],
      ∀ (μZ : Measure R.splitComponent) (dg : Measure G) [μZ.IsHaarMeasure] [dg.IsHaarMeasure],
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.lieGroup ∞
    letI := R.t2Space
    letI := R.secondCountableTopology
    letI : SecondCountableTopology R.maximalCompact :=
      TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
    let S := P.normalizedInductionSpace σ ν
    let dk := R.maximalCompactHaar
    let π := P.normalizedInduction σ ν
    ∃ (a : TwistedAction B ψ (P.normalizedInduction σ ν))
      (θ : R.maximalCompact ≃ₜ* R.maximalCompact) (c : ℝ≥0)
      (χ : R.splitComponent →* ℂˣ) (r : ℝ),
      Isometry (a.op δ) ∧ (∀ k, (θ k : G) = B.ad δ k) ∧ 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul
        (((P.leviSliceProductMeasure μM μA).prod μN).prod dk) ∧
      Continuous χ ∧ (∀ H : R.lieSplitComponent,
        Complex.exp (ν (P.centralSplitInclusion H)) =
          (χ ⟨R.exp H.val, R.exp_mem_splitComponent H.property⟩ : ℂ)⁻¹) ∧
      0 < r ∧ dg = ENNReal.ofReal r • splitProductMeasure μ μZ ∧
      ∀ f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G,
        let I := integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action dg f
        ∃ F : C_c(R.zeroGroup, ℂ),
          (∀ h, F h = (r : ℂ) * splitAverage χ μZ ⟨f.val, f.property⟩ (h : G)) ∧
          I = P.compactSupportInductionAction σ ν μ F ∧
          let g := fun m : P.zeroLeviSubgroup => ∫ p, (ψ p.1 * ((c : ℝ) : ℂ)) *
            P.inducedLeviTestCoefficient ν F p.1⁻¹ (θ p.1⁻¹) m p.2 ∂dk.prod (μA.prod μN)
          (∀ χM, g ∈ TestFunction P.zeroLevi χM) ∧
          ∃ A : C(R.maximalCompact × R.maximalCompact, σ.Space →L[ℂ] σ.Space),
            (∀ k l x, A (k, l) x = (ψ l)⁻¹ • (((c : ℝ) : ℂ) •
              P.inducedLeviKernel μM μA μN σ ν F (k, θ l) (U x))) ∧
            continuousOperatorKernel dk A =
              (S.subtypeL.comp (I.comp (a.op δ))).comp S.orthogonalProjectionOnto ∧
            ∀ x, (∫ k, A (k, k) x ∂dk) =
              ∫ m, g (P.zeroLeviZeroGroupEquiv m) • σ.action m (U x) ∂μM

end Langlands.Stabilization.Local.WeightedReal
