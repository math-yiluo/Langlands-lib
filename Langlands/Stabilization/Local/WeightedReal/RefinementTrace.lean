import Langlands.Stabilization.Local.WeightedReal.RefinementModel
import Langlands.Stabilization.Local.WeightedReal.LeviAction

/-! # The weighted trace of a smooth test on a parabolic refinement -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.RealReductive
open Langlands.Endoscopy Langlands.Endoscopy.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Local.ConstantTerm Langlands.Analysis.IsotypicBlockTrace
open scoped ContDiff Manifold CompactlySupported NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z t i

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option maxHeartbeats 1200000 in
/-- A fibre weight on the refinement and projected equations for the weighted
operator identify its trace with the weighted normalized constant term. -/
def RefinementTraceStatement
    (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (X : Type w) [TopologicalSpace X]
    (Y : Type t) [TopologicalSpace Y] : Prop :=
  ∀ (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R)
    (Q : ParabolicPair P.zeroLevi) (σ : HilbertRepresentation.{v,z} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (ν : P.ComplexDual)
    (B : TwistedSpace G X) (hB : B.IsTopological) (C : TwistedSpace P.leviSubgroup Y)
    (L : LeviChart B C), (∀ z, L.i z = (z : G)) →
    ∀ (n : P.nilradicalSubgroup ≃ₜ* L.U) (k : R.maximalCompact ≃ₜ* L.K),
    (∀ x, (n x : G) = x) → (∀ x, (k x : G) = x) →
    letI := R.locallyCompactSpace
    ∀ y : Y, (∃ (r : ℕ) (a : P.leviSubgroup), r ≠ 0 ∧ (a : G) ∈ P.zeroLeviSubgroup ∧
      ∀ u : L.U, ((L.adU y)^[r] u : G) = (a : G) * u * (a : G)⁻¹) →
    let δ := L.j y
    ∀ ψ₀ : G →* ℂˣ, Continuous ψ₀ →
    let ψ := (Units.coeHom ℂ).comp ψ₀
    ∀ (θ₀ : P.zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup),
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
    ∀ [MeasurableSpace R.splitComponent] [BorelSpace R.splitComponent]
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
    let j := S.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ eL : (P.leviSlice × R.splitComponent) ≃ₜ* P.leviSubgroup,
      (∀ l a, (eL (l, a) : G) = ((l : R.zeroGroup) : G) * a) ∧
      let dm := ((P.leviSliceProductMeasure μM μA).prod μZ).map eL
      ∀ (φ : X → ℂ) (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G),
        (∀ g, f.val g = φ (B.left g δ)) →
        let A := (integratedManifoldTestAction 𝓘(ℝ, R.lieAlgebra) π.action π.continuous_action dg f).comp
          (b.op δ)
        let Λ := fun (x : τ.Space) z => (Complex.exp (ν (P.splitCoord z)) *
          L.constantTerm dg dm ψ₀ φ (C.left z y)) • τ.action (P.zeroLeviPart z) (V x)
        dm.IsHaarMeasure ∧ (∀ x, Integrable (Λ x) dm) ∧
        ∀ {E : Submodule ℂ π.Space} {I : Type i} (H : I → Submodule ℂ E)
          [∀ i, FiniteDimensional ℂ (H i)] (ℓ : ∀ i, π.Space →L[ℂ] H i),
          (∀ T : π.Space →L[ℂ] π.Space, IsTraceClass T →
            HasSum (fun i => LinearMap.trace ℂ (H i) (actionOnType _ (ℓ i) T).toLinearMap)
              (operatorTrace T)) →
          ∀ (M : ∀ i, H i →L[ℂ] H i) (D : Submodule ℂ τ.Space) (W : D →ₗ[ℂ] τ.Space),
          IsClosedWeight D W → (∀ i, ActsFibrewise (H i) (M i) j D W) →
          ∀ T : π.Space →L[ℂ] π.Space, IsTraceClass T → (∀ x i, ℓ i (T x) = M i (ℓ i (A x))) →
          ∃ Z : τ.Space →L[ℂ] τ.Space, IsTraceClass Z ∧ operatorTrace T = operatorTrace Z ∧
            HasSum (fun i => weightedBlock (V := ↥(H i)) (M i) (actionOnType _ (ℓ i) A))
              (operatorTrace Z) ∧
            ∀ x, ∃ h : (∫ z, Λ x z ∂dm) ∈ D, W ⟨∫ z, Λ x z ∂dm, h⟩ = Z x

end Langlands.Stabilization.Local.WeightedReal
