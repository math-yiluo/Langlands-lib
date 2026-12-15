import Langlands.Endoscopy.Real.ExtensionTransportStatement

/-! # Stability from an injective labelling of disconnected representatives -/

open SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t

/-- Representatives of the disconnected fibre satisfy containment on restriction,
separation of labels by equivalence classes and compatibility with twists. -/
def IsSeparatedPacketLift {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
    {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}
    (π : HilbertRepresentation.{u,w} G)
    (R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A)) : Prop :=
  (∀ ρ, (R ρ).IsIrreducible ∧ (R ρ).IsUnitary) ∧
  (∀ ρ, ∃ j : π.Space →ₗᵢ[ℂ] (R ρ).Space,
    ∀ g x, j (π.action g x) = (R ρ).action (inl g) (j x)) ∧
  (∀ ρ σ, (R ρ).IsEquivalent (R σ) → ρ = σ) ∧ MatchesUpToEquivalence R

/-- For an injective and twist-compatible lift at index two, the constituent is
stable under the second component and all its isometric inclusions are onto. -/
def PacketStabilityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A]
    (a : A) (_ : a ≠ 1) (_ : ∀ b : A, b = 1 ∨ b = a)
    (φ : A →* MulAut G) {C : Type t} [CommGroup C] [Finite C]
    (q : C →* A), Function.Surjective q →
    ∀ (η : q.ker →* ℂˣ) (π : HilbertRepresentation.{u,w} G), π.IsIrreducible →
    ∀ R : ComponentExtension q η → HilbertRepresentation.{max u v,s} (G ⋊[φ] A),
      IsSeparatedPacketLift π R →
      (∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ a g) (U x)) ∧
      ∀ ρ (j : π.Space →ₗᵢ[ℂ] (R ρ).Space),
        (∀ g x, j (π.action g x) = (R ρ).action (inl g) (j x)) → Function.Surjective j

end Langlands.Endoscopy.Real
