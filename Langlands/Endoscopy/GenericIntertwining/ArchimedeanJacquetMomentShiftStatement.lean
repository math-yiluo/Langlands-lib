import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylMoment
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire

/-! # Scalar Jacquet continuation by determinant shifts -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory

universe u v b

/-- A common cone of continuation for all determinant moments suffices for
scalar continuation of the unweighted integrals to every translated cone. -/
def JacquetMomentShift : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space),
    (∃ t : ℝ, ∀ (j : ℕ) (e : P.nilradicalCoeffSpace j) (F : P.normalizedInductionSmooth σ 0),
      ∃ J : P.ComplexDual → ℂ,
        (∀ p : ℂ → P.ComplexDual, ParameterLine p →
          AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate t)) ∧
        ∃ s : ℝ, ∀ x ∈ P.positiveConeTranslate s,
          let f := fun n : c.domain =>
            e.val (n.val⁻¹ * c.long) * integrand c χ ω (flatTransport σ 0 x F) n
          Integrable f c.μ ∧ J x = ∫ n, f n ∂c.μ) →
    ∀ (F : P.normalizedInductionSmooth σ 0) (r : ℝ), ∃ J : P.ComplexDual → ℂ,
      (∀ p : ℂ → P.ComplexDual, ParameterLine p →
        AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate r)) ∧
      ∃ s : ℝ, ∀ x ∈ P.positiveConeTranslate s,
        J x = ∫ n, integrand c χ ω (flatTransport σ 0 x F) n ∂c.μ

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
