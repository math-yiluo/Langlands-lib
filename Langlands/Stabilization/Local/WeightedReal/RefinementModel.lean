import Langlands.Stabilization.Local.WeightedReal.FullLeviKernel
import Langlands.Stabilization.Local.WeightedReal.RefinementTwist
import Langlands.Stabilization.Local.WeightedReal.SmoothDescent

/-! # A compact model of a face from parabolic refinement -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t i

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Realize the compact model on a parabolic refinement using a closed
weight on the zero Levi, provided its fibre identities and its traces on the
explicit averaged tests are known. -/
def RefinementModelStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type w) [TopologicalSpace X] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (Q : ParabolicPair P.zeroLevi) (σ : HilbertRepresentation.{v,z} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (ν : P.ComplexDual)
    (B : TwistedSpace G X) (hB : B.IsTopological) (δ : X) (ψ : G →* ℂ)
    (θ₀ : P.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup),
    (∀ m, (θ₀ m : G) = B.ad δ (m : G)) → UnitaryCharacter ψ → R.IsInnerType →
    let τ := Q.normalizedInduction σ νQ
    let P' := P.refinement Q
    let σ' := P.refinementCoefficient Q σ
    let ν' := P.parabolicRefinementParameter Q νQ ν
    let π := P'.normalizedInduction σ' ν'
    let e := P.refinementEquivalence Q σ νQ ν
    ∀ (U : σ.Space →L[ℂ] σ.Space) (V : τ.Space ≃ₗᵢ[ℂ] τ.Space) (b : TwistedAction B ψ π),
    τ.IsUnitary → TopologicalSpace.SeparableSpace τ.Space →
    CompatibleInductionTwist P τ ν (B.continuousAd hB δ) ψ V →
    TransformsSections Q σ νQ θ₀ (ψ.comp P.zeroLeviSubgroup.subtype) U
      V.toContinuousLinearEquiv.toContinuousLinearMap →
    TransformsSections P' σ' ν' (B.continuousAd hB δ) ψ U (b.op δ) →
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
    let S := P.normalizedInductionSpace τ ν
    let dk := R.maximalCompactHaar
    let j := S.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ (θ : R.maximalCompact ≃ₜ* R.maximalCompact) (c : ℝ≥0)
      (χ : R.splitComponent →* ℂˣ) (r : ℝ)
      (F : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G → C_c(R.zeroGroup, ℂ)),
      (∀ k, (θ k : G) = B.ad δ k) ∧ 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul
        (((P.leviSliceProductMeasure μM μA).prod μN).prod dk) ∧
      Continuous χ ∧ (∀ H : R.lieSplitComponent,
        Complex.exp (ν (P.centralSplitInclusion H)) =
          (χ ⟨R.exp H.val, R.exp_mem_splitComponent H.property⟩ : ℂ)⁻¹) ∧
      0 < r ∧ dg = ENNReal.ofReal r • splitProductMeasure μ μZ ∧
      (∀ f h, F f h = (r : ℂ) * splitAverage χ μZ ⟨f.val, f.property⟩ (h : G)) ∧
      let g := fun f (m : P.zeroLeviSubgroup) => ∫ p, (ψ p.1 * ((c : ℝ) : ℂ)) *
        P.inducedLeviTestCoefficient ν (F f) p.1⁻¹ (θ p.1⁻¹) m p.2 ∂dk.prod (μA.prod μN)
      (∀ f χM, g f ∈ TestFunction P.zeroLevi χM) ∧
      ∀ {Y : Type t} (f : Y → ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G)
        {E : Submodule ℂ π.Space} {I : Type i} (p : I → E →ₗ[ℂ] E)
        (M : ∀ i, (p i).range →L[ℂ] (p i).range) (D : Submodule ℂ τ.Space) (W : D →ₗ[ℂ] τ.Space),
        IsClosedWeight D W → (∀ i, ActsFibrewise (p i).range (M i) j D W) →
        ∀ J : Y → ℂ, (∀ y, ∃ L : τ.Space →L[ℂ] τ.Space, IsTraceClass L ∧ operatorTrace L = J y ∧
          ∀ x, let a := ∫ m, g (f y) (P.zeroLeviZeroGroupEquiv m) • τ.action m (V x) ∂μM
               ∃ h : a ∈ D, W ⟨a, h⟩ = L x) →
        HasFaceModel.{max v z,i,t,v,max v z} p M (fun y =>
          (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action dg (f y)).comp
            (b.op δ)) J

end Langlands.Stabilization.Local.WeightedReal
