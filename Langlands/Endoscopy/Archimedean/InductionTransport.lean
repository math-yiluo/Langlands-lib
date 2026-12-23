import Langlands.Endoscopy.Archimedean.InductionSections
import Langlands.Endoscopy.Archimedean.InducedOmegaCharacter

/-! # Unitary transport between normalized inductions -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w w'

namespace Induction

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
  (θ : G ≃* G) (ω : G →* ℂ)

/-- A change of inducing subgroup and an isometry of the inducing spaces,
intertwining the normalized inducing actions up to the character `ω`. -/
structure TransportData where
  continuous : Continuous θ
  continuous_symm : Continuous θ.symm
  unitary : UnitaryCharacter ω
  subgroup : ∀ s, θ s ∈ Q.inducingSubgroup ↔ s ∈ P.inducingSubgroup
  op : σ.Space ≃ₗᵢ[ℂ] τ.Space
  intertwines : ∀ (s : P.inducingSubgroup) (t : Q.inducingSubgroup), θ s = t → ∀ x,
    Q.inducingRep τ η t (op x) = ω s • op (P.inducingRep σ ν s x)

variable {P σ ν Q τ η θ ω}

/-- The isometry is specified on continuous sections by a single positive
normalization and the inverse character for the left translation model. -/
def TransportData.IsTransport (A : TransportData P σ ν Q τ η θ ω)
    (U : P.normalizedInductionSpace σ ν ≃ₗᵢ[ℂ] Q.normalizedInductionSpace τ η) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ F : sections P σ ν, ∃ D : sections Q τ η,
    (∀ x, D.val (θ x) = ω x⁻¹ • A.op (F.val x)) ∧
    U (embed P σ ν F) = (c : ℂ) • embed Q τ η D

end Induction

open Langlands.Endoscopy.Archimedean.Induction in
/-- Unitary transport and the point operator obtained by composing with
an ordinary unitary intertwiner back to the original induction. -/
def InductionTransportStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
    (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
    (X : Type v) (B : TwistedSpace G X) (δ : X) (ω : G →* ℂ)
    (A : TransportData P σ ν Q τ η (B.ad δ) ω),
    σ.IsUnitary → (∀ Y, (ν Y).re = 0) → τ.IsUnitary → (∀ Y, (η Y).re = 0) →
      (∃! U, A.IsTransport U) ∧ ∀ U, A.IsTransport U →
        (∀ g x, Q.normalizedInductionRep τ η (B.ad δ g) (U x) =
          ω g • U (P.normalizedInductionRep σ ν g x)) ∧
        ∀ J : Q.normalizedInductionSpace τ η ≃ₗᵢ[ℂ] P.normalizedInductionSpace σ ν,
          (∀ g x, J (Q.normalizedInductionRep τ η g x) = P.normalizedInductionRep σ ν g (J x)) →
          ∃ T : TwistedIntertwiner B ω (P.normalizedInduction σ ν) δ, ∀ x, T.op x = J (U x)

end Langlands.Endoscopy.Archimedean
