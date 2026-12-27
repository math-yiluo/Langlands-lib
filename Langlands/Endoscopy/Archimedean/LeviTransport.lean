import Langlands.Endoscopy.Archimedean.LiftInduction

/-! # Transport of full Levi data and left translation by a Levi element -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w w'

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Positive unitary transport whose action on inducing vectors is specified
in the full Levi models. -/
def IsLeviTransport (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (ν : P.ComplexDual) (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.leviSubgroup)
    (η : Q.ComplexDual) (a : G ≃* G) (ω : G →* ℂ) (L : σ.Space ≃ₗᵢ[ℂ] τ.Space)
    (U : P.normalizedInductionSpace (σ.restrictToZeroLevi P) ν ≃ₗᵢ[ℂ]
      Q.normalizedInductionSpace (τ.restrictToZeroLevi Q) η) : Prop :=
  ∃ A : TransportData P (σ.restrictToZeroLevi P) ν Q (τ.restrictToZeroLevi Q) η a ω,
    (∀ x, A.op x = L x) ∧ A.IsTransport U

/-- Full Levi intertwining induces a unique positive unitary transport.
Changing the target by a Levi translation and a phase changes this
transport by the same translation and phase on the induced space. -/
def LeviTransportStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup) (ν : P.ComplexDual)
    (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w'} Q.leviSubgroup) (η : Q.ComplexDual)
    (a : G ≃* G) (ω : G →* ℂ) (L : σ.Space ≃ₗᵢ[ℂ] τ.Space),
    σ.IsUnitary → τ.IsUnitary → (∀ Y, (ν Y).re = 0) → (∀ Y, (η Y).re = 0) →
    (∀ Y x, σ.action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) →
    (∀ Y x, τ.action (Q.splitPartExp Y) x = Complex.exp (η Y) • x) →
    Continuous a → Continuous a.symm → UnitaryCharacter ω →
    (∀ g, a g ∈ Q.leviSubgroup ↔ g ∈ P.leviSubgroup) →
    (∀ g, a g ∈ Q.nilradicalSubgroup ↔ g ∈ P.nilradicalSubgroup) →
    (∀ (s : P.leviSubgroup) (t : Q.leviSubgroup), a s = t → ∀ x,
      τ.action t (L x) = ω s • L (σ.action s x)) →
    (∃! U, IsLeviTransport P σ ν Q τ η a ω L U) ∧
    ∀ (b : G ≃* G) (K : σ.Space ≃ₗᵢ[ℂ] τ.Space) (m : Q.leviSubgroup) (z : Circle),
      (∀ g, b g = (m : G) * a g * (m : G)⁻¹) →
      (∀ x, K x = (z : ℂ) • τ.action m (L x)) →
      ∀ U V, IsLeviTransport P σ ν Q τ η a ω L U →
        IsLeviTransport P σ ν Q τ η b ω K V →
        ∀ x, V x = (z : ℂ) • Q.normalizedInductionRep (τ.restrictToZeroLevi Q) η m (U x)

end Langlands.Endoscopy.Archimedean.Induction
