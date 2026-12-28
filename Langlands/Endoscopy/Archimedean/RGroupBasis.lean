import Langlands.Endoscopy.Archimedean.WeylOperator

/-! # The commutant basis from ordinary self-intertwiners -/

open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

/-- The projective classes indexed by the ordinary R-group, realized as
sets of unitary operators in the fixed induced model. -/
def operatorClasses {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual) :
    Set (Set (P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν ≃ₗᵢ[ℂ]
      P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν)) :=
  Set.range fun v : weylStabilizer P.leviSubgroup σ => {Z | IsWeylOperator P σ ν v Z}

/-- One unitary operator from each distinct projective class gives a
basis of the bounded commutant of normalized discrete series induction. -/
def RGroupBasisStatement : Prop :=
  DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
      DiscreteData P σ ν →
      ∃ b : Module.Basis (operatorClasses P σ ν) ℂ
          (commutingOperators (P.normalizedInduction (σ.restrictToZeroLevi P) ν)),
        ∀ i, ∃ Z ∈ i.val, ∀ x, (b i).val x = Z x

end Langlands.Endoscopy.Archimedean.Induction
