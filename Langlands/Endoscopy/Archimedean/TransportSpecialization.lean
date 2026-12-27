import Langlands.Endoscopy.Archimedean.InductionTransport
import Langlands.Representation.RealReductive.VoganUnitaryShift

/-! # Specialization of transport in the compact picture -/

noncomputable section
open Langlands.RealReductive Filter Topology

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w w'

/-- Transport by a fixed automorphism and fixed inducing isometry specializes strongly
under pointwise vanishing imaginary displacements of the source parameter. -/
def TransportSpecializationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (θ : G ≃* G) (ω : G →* ℂ) (A : TransportData P σ ν Q τ η θ ω)
    (μ : ℝ → P.ComplexDual) (β : ℝ → Q.ComplexDual)
    (B : ∀ t, TransportData P σ (ν + μ t) Q τ (β t) θ ω),
    (∀ t, (B t).op = A.op) → (∀ t Y, (μ t Y).re = 0) →
    (∀ Y, Tendsto (fun t => μ t Y) (𝓝 0) (𝓝 0)) →
    ∀ (U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η)
      (V : ∀ t, P.normalizedInductionSpace σ (ν + μ t) ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ (β t)),
      A.IsTransport U → (∀ t, (B t).IsTransport (V t)) →
      ∀ x, Tendsto (fun t => (Q.compactParameterChange τ η (β t)).symm
        (V t (P.compactParameterChange σ ν (ν + μ t) x))) (𝓝 0) (𝓝 (U x))

end Langlands.Endoscopy.Archimedean.Induction
