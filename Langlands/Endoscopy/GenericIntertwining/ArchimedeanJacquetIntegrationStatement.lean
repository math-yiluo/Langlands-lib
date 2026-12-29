import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentGenerationStatement

/-! # Integrating the infinitesimal Whittaker equations -/

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module
open scoped _root_.Topology

universe u v b

/-- A grading for which the infinitesimal equations on the listed
generators imply the full character law for continuous functionals. -/
def JacquetGradingIntegration : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ), GenericCell B P c χ →
    ∃ d : JacquetGrading R χ, ∀ (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
      (x : P.ComplexDual) (J : Dual ℂ (P.normalizedInductionSmooth σ x)),
      σ.IsUnitary → Continuous[P.smoothInductionTopology σ x, inferInstance] J →
      (∀ i F, J (indDerivative σ x (d.X i) F) = d.ψ (d.X i) * J F) →
      ∀ (u : U) F, J (Ind P σ x u F) = (χ u : ℂ) * J F

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
