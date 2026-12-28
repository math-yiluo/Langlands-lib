import Langlands.Endoscopy.Archimedean.RGroupBasis
import Langlands.Endoscopy.Archimedean.WeylProduct

/-! # The commutant criterion for trivial ordinary Weyl kernel -/

open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

/-- The full dimension condition detects trivial `W₀`. In that case any
choice of unitary operators over the stabilizer gives a commutant basis. -/
def RGroupCriterionStatement : Prop :=
  DiscreteParabolicChangeStatement.{d,u,w} → RGroupBasisStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
      DiscreteData P σ ν →
      (FullCommutant P σ ν ↔ weylKernel P σ ν = {((1 : G) : G ⧸ P.leviSubgroup)}) ∧
      (FullCommutant P σ ν →
        let E := P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν
        ∀ Z : weylStabilizer P.leviSubgroup σ → (E ≃ₗᵢ[ℂ] E),
          (∀ v : weylStabilizer P.leviSubgroup σ, IsWeylOperator P σ ν v.val (Z v)) →
          ∃ b : Module.Basis (weylStabilizer P.leviSubgroup σ) ℂ
            (commutingOperators (P.normalizedInduction (σ.restrictToZeroLevi P) ν)),
            ∀ v x, (b v).val x = Z v x)

end Langlands.Endoscopy.Archimedean.Induction
