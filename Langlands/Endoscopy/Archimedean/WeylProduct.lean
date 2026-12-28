import Langlands.Endoscopy.Archimedean.WeylOperator

/-! # The projective action of the Weyl stabilizer -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

/-- Cosets whose operator circle contains the identity, i.e. the projective kernel. -/
def weylKernel {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual) : Set (G ⧸ P.leviSubgroup) :=
  {v | IsWeylOperator P σ ν v (LinearIsometryEquiv.refl ℂ _)}

/-- The circles of self-intertwiners multiply over the Weyl stabilizer.
The relative coset lies in the kernel exactly when two operators agree up to phase. -/
def WeylProductStatement : Prop :=
  DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
      DiscreteData P σ ν →
      let E := P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν
      ((1 : G) : G ⧸ P.leviSubgroup) ∈ weylKernel P σ ν ∧
      ∀ (g : G) (Z : E ≃ₗᵢ[ℂ] E), IsWeylOperator P σ ν g Z →
        IsWeylOperator P σ ν (g⁻¹ : G) Z.symm ∧
        ∀ (h : G) (T : E ≃ₗᵢ[ℂ] E), IsWeylOperator P σ ν h T →
          IsWeylOperator P σ ν (g * h : G) (T.trans Z) ∧
          (((g⁻¹ * h : G) : G ⧸ P.leviSubgroup) ∈ weylKernel P σ ν ↔
            ∃ a : Circle, ∀ x, T x = (a : ℂ) • Z x)

end Langlands.Endoscopy.Archimedean.Induction
