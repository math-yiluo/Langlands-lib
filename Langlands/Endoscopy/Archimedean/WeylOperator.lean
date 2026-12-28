import Langlands.Endoscopy.Archimedean.DiscreteParabolicChange
import Langlands.Endoscopy.Archimedean.LeviTransport
import Langlands.Endoscopy.Archimedean.MoveParabolic
import Langlands.Endoscopy.Archimedean.EllipticParameter

/-! # Self-intertwining operators from the Weyl stabilizer -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A normalizing element and a unitary lift of its action on the inducing data. -/
structure StabilizerLift (M : Subgroup G) (σ : HilbertRepresentation.{u,w} M) where
  g : G
  maps : ∀ x, MulAut.conj g x ∈ M ↔ x ∈ M
  L : σ.Space ≃ₗᵢ[ℂ] σ.Space
  intertwines : ∀ s t : M, MulAut.conj g s = t → ∀ x, σ.action t (L x) = L (σ.action s x)

/-- The self-intertwiner for the coset `v`, using positive unitary transport
to the conjugated chamber and a specializing unitary change back to `P`. -/
def IsWeylOperator (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (ν : P.ComplexDual) (v : G ⧸ P.leviSubgroup)
    (Z : P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν ≃ₗᵢ[ℂ]
      P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν) : Prop :=
  ∃ (A : StabilizerLift P.leviSubgroup σ) (c : ChamberPoint P),
    (A.g : G ⧸ P.leviSubgroup) = v ∧
    MulAut.conj A.g (P.splitPartExp P.regularElement) = (P.splitPartExp c.point : G) ∧
    ∃ U, IsLeviTransport P σ ν c.pair σ ν (MulAut.conj A.g) 1 A.L U ∧
    ∃ J, IsLimitIntertwiner c.pair (σ.restrictToZeroLevi c.pair) ν
      P (σ.restrictToZeroLevi P) ν J ∧
    ∀ x, Z x = P.normalizedInductionRep (σ.restrictToZeroLevi P) ν A.g⁻¹ (J (U x))

/-- The unitary operators attached to each stabilizer coset form a nonempty
circle in the commutant, assuming ordinary parabolic change. -/
def WeylOperatorStatement : Prop :=
  DiscreteParabolicChangeStatement.{d,u,w} →
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}, R.IsConnectedRealPoints → R.IsInnerType →
    ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual),
      DiscreteData P σ ν → ∀ v : G ⧸ P.leviSubgroup,
        (v ∈ weylStabilizer P.leviSubgroup σ ↔ ∃ Z, IsWeylOperator P σ ν v Z) ∧
        ∀ Z, IsWeylOperator P σ ν v Z →
          let π := P.normalizedInduction (σ.restrictToZeroLevi P) ν
          Intertwines π π Z ∧
          ∀ T, IsWeylOperator P σ ν v T ↔ ∃! a : Circle, ∀ x, T x = (a : ℂ) • Z x

end Langlands.Endoscopy.Archimedean.Induction
