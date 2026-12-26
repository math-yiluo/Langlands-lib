import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat

/-! # Reconstructing Whittaker families from scalar Jacquet continuations -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

/-- Scalar continuation on every translated positive cone, separately for
individual compact profiles, suffices for an entire Whittaker family. -/
def ScalarJacquetGluing : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space),
    GenericCell B P c χ → σ.IsUnitary → SmoothWhittaker c χ σ ω →
    (∃ t : ℝ, ∀ x ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ x,
      Integrable (integrand c χ ω F) c.μ) →
    (∀ (F : P.normalizedInductionSmooth σ 0) (r : ℝ), ∃ J : P.ComplexDual → ℂ,
      (∀ p : ℂ → P.ComplexDual, ParameterLine p →
        AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate r)) ∧
      ∃ s : ℝ, ∀ x ∈ P.positiveConeTranslate s,
        J x = ∫ n, integrand c χ ω (flatTransport σ 0 x F) n ∂c.μ) →
    ∃ Ω, EntireJacquet c χ σ ω Ω

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
