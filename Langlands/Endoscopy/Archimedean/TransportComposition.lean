import Langlands.Endoscopy.Archimedean.LeviTransport

/-! # Composition of positive transports for full Levi data -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w w' w''

/-- The second character pulls back along the first automorphism, and the
composite requires no additional phase. -/
def TransportCompositionStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual)
    (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.leviSubgroup) (η : Q.ComplexDual)
    (S : ParabolicPair R) (δ : HilbertRepresentation.{u,w''} S.leviSubgroup) (μ : S.ComplexDual)
    (a b : G ≃* G) (ω χ κ : G →* ℂ) (L : σ.Space ≃ₗᵢ[ℂ] τ.Space) (K : τ.Space ≃ₗᵢ[ℂ] δ.Space)
    (U : P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν ≃ₗᵢ[ℂ]
      Q.normalizedInductionSpace (τ.restrictToZeroLevi Q) η)
    (V : Q.normalizedInductionSpace (τ.restrictToZeroLevi Q) η ≃ₗᵢ[ℂ]
      S.normalizedInductionSpace (δ.restrictToZeroLevi S) μ),
    IsLeviTransport P σ ν Q τ η a ω L U → IsLeviTransport Q τ η S δ μ b χ K V →
    (∀ x, κ x = χ (a x) * ω x) →
    IsLeviTransport P σ ν S δ μ (a.trans b) κ (L.trans K) (U.trans V)

end Langlands.Endoscopy.Archimedean.Induction
