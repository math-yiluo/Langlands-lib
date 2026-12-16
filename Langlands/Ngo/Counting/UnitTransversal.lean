import Langlands.Endoscopy.ActionOrbital
import Langlands.Group.TwistedCoset
import Langlands.Ngo.Counting.TwistedPoint

/-! # Finite double coset representatives from the twisted quotient -/

namespace Langlands.Ngo.Counting

open CategoryTheory MulAction Endoscopy.ActionOrbital

universe u v w t

/-- Given descent for one twist, a finite skeleton supplies a unit transversal
for the corresponding rational orbit. -/
def UnitTransversalStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    [Finite (Skeleton (TwistedGroupoid σ τ he))] (p : P)
    (G : Type w) [Group G] (X : Type t) [MulAction G X] (x : X)
    (K : Subgroup G) (U : Set X), (∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) →
    ∀ ρ : stabilizer G x →* P, (∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p) →
    ∀ (e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K x U)),
    (∀ (a : stabilizer G x) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
      a.val • (e m).val = (e n).val) →
    ∃ S : Finset G, IsUnitTransversal G x K U S

end Langlands.Ngo.Counting
