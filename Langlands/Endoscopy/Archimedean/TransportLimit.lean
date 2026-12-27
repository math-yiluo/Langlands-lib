import Langlands.Endoscopy.Archimedean.InductionLimit

/-! # Transport of change-of-parabolic operators at imaginary parameters -/

namespace Langlands.Endoscopy.Archimedean.Induction
open Langlands.RealReductive

universe d u w w'

/-- Transport by the same automorphism and character at both ends preserves
strong specialization of an ordinary intertwining operator. -/
def TransportLimitStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{u,w} P'.zeroLeviSubgroup) (ν' : P'.ComplexDual)
    (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (Q' : ParabolicPair R) (τ' : HilbertRepresentation.{u,w'} Q'.zeroLeviSubgroup) (η' : Q'.ComplexDual)
    (θ : G ≃* G) (ω : G →* ℂ)
    (A : TransportData P σ ν Q τ η θ ω) (B : TransportData P' σ' ν' Q' τ' η' θ ω),
    P'.leviSubgroup = P.leviSubgroup → Q'.leviSubgroup = Q.leviSubgroup →
    (∀ m ∈ P.leviSubgroup, θ m ∈ Q.leviSubgroup) →
    (∀ n ∈ P.nilradicalSubgroup, θ n ∈ Q.nilradicalSubgroup) →
    (∀ n ∈ P'.nilradicalSubgroup, θ n ∈ Q'.nilradicalSubgroup) →
    σ.IsUnitary → σ'.IsUnitary → τ.IsUnitary → τ'.IsUnitary →
    (∀ Y, (ν Y).re = 0) → (∀ Y, (ν' Y).re = 0) →
    (∀ Y, (η Y).re = 0) → (∀ Y, (η' Y).re = 0) →
    ∀ (U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η)
      (V : P'.normalizedInductionSpace σ' ν' ≃ₗᵢ[ℂ] Q'.normalizedInductionSpace τ' η')
      (J : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] P'.normalizedInductionSpace σ' ν'),
      A.IsTransport U → B.IsTransport V → IsLimitIntertwiner P σ ν P' σ' ν' J →
      IsLimitIntertwiner Q τ η Q' τ' η' (U.symm.trans (J.trans V))

end Langlands.Endoscopy.Archimedean.Induction
