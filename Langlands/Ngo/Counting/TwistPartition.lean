import Langlands.Ngo.Counting.FixedMass

/-! # Partition by rational classes using the transporter at Frobenius -/

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset

universe u v w t r

/-- The twist of every object lifts to an ambient coboundary. Projecting
the transporter cocycles of a complete set of rational representatives
then indexes a partition of the twisted groupoid. -/
def TwistPartitionStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (K : Subgroup G)
    (hK : ∀ k ∈ K, σ k ∈ K), (∀ k ∈ K, ∃ a ∈ K, k * σ a = a) →
    ∀ (X : Type v) [MulAction G X] (x : X),
    (∀ a d : stabilizer G x, Commute a d) →
    ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (φ : stabilizer G x →* P),
    Function.Surjective φ →
    (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
    (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
    ∀ (M : Type t) [MulAction P M] (τ : M ≃ M) (he : ∀ h m, τ (h • m) = s h • τ m)
      (D : M → G ⧸ K), (∀ m, D (τ m) = twist σ K hK 1 (D m)) →
    (∀ a m, D (φ a • m) = a.val • D m) →
    ∀ z : TwistedGroupoid s τ he,
      (∀ j, φ j = z.back.twist → ∃ g : G, g⁻¹ * σ g = j.val) ∧
      ∀ (C : Type r) (g : C → G) (j : C → stabilizer G x),
        (∀ c, (g c)⁻¹ * σ (g c) = (j c).val) →
        (∀ a : G, a⁻¹ * σ a ∈ stabilizer G x →
          ∃! c : C, ∃ b : rational σ, b.val • (a • x) = g c • x) →
        ∃! c : C, twistClass s τ he (φ (j c)) z

end Langlands.Ngo.Counting
