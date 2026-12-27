import Langlands.Endoscopy.Archimedean.OmegaRepresentation
import Langlands.Analysis.ContinuousOperatorKernel

/-! # The kernel of a twisted action in a compact model -/

noncomputable section

open MeasureTheory Langlands.Endoscopy.Archimedean Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v

/-- Postcomposing the argument of an integral operator with a twist on a closed
compact model replaces its kernel by an explicit continuous kernel on the full
space. Inverting the diagonal variable changes the inverse character to the
character in the constant term. -/
def TwistedKernelStatement : Prop :=
  ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (θ : K ≃ₜ* K) (ω : K →* ℂ) (U : E ≃ₗᵢ[ℂ] E), UnitaryCharacter ω →
    ∀ (S : Submodule ℂ (Lp E 2 μ)) [CompleteSpace S] (I τ : S →L[ℂ] S),
      Function.Surjective τ →
      Dense {v : S | ∀ᵐ k ∂μ, S.subtypeL (τ v) (θ k) = (ω k)⁻¹ • U (S.subtypeL v k)} →
    ∀ A : C(K × K, E →L[ℂ] E),
      continuousOperatorKernel μ A = (S.subtypeL.comp I).comp S.orthogonalProjectionOnto →
      ∃ B : C(K × K, E →L[ℂ] E),
        (∀ k l, B (k, l) = (ω l)⁻¹ • (A (k, θ l)).comp U.toContinuousLinearEquiv.toContinuousLinearMap) ∧
        continuousOperatorKernel μ B =
          (S.subtypeL.comp (I.comp τ)).comp S.orthogonalProjectionOnto ∧
        (∫ k, B (k, k) ∂μ) =
          ∫ k, ω k • (A (k⁻¹, θ k⁻¹)).comp U.toContinuousLinearEquiv.toContinuousLinearMap ∂μ

end Langlands.Stabilization.Local.WeightedReal
