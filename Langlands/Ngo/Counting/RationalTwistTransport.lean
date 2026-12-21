import Langlands.Ngo.Counting.FrobeniusModel
import Langlands.GroupTheory.TwistCoinvariants

/-! # Descending the conjugate torus action and changing trivialization -/

namespace Langlands.Ngo.Counting

open GroupTheory Function

universe u v w r l

/-- The action of a rational torus element after changing coordinates by `b`. -/
def DescendsConjugation {A : Type u} [Group A] {T : Type v} [Group T]
    {H : Type w} [Group H] {G : Type r} [Group G]
    (f : A →* T) (i : H →* G) (t : T →* G) (b : G) (d : A →* H) : Prop :=
  ∀ a, t (f a) * b = b * i (d a)

/-- The descended homomorphism is unique, and simultaneous changes of
representative and trivialization act by rational conjugacy. -/
def RationalTwistTransportStatement : Prop :=
  ∀ {A : Type u} [CommGroup A] {T : Type v} [CommGroup T]
    (f : A →* T) (M : Subgroup A) (σ : T ≃* T) (V : Subgroup T),
    IsFrobeniusModel f M σ V →
    ∀ {H : Type w} [Group H] {G : Type r} [Group G]
      (i : H →* G) (K : Subgroup H) (ρ : G ≃* G) (U : Subgroup G),
      IsFrobeniusModel i K ρ U →
      ∀ (t : T →* G), (∀ x, ρ (t x) = t (σ x)) →
      ∀ {P : Type l} [CommGroup P] (κ : T →* P) (s : P ≃* P),
        Surjective κ → κ.ker = V → (∀ x, s (κ x) = κ (σ x)) →
        ∀ z b, t z * ρ b = b →
          (∃! d, DescendsConjugation f i t b d) ∧
          ∀ d, DescendsConjugation f i t b d →
            (Injective t → Injective d) ∧
            ∀ z' b' d', t z' * ρ b' = b' → DescendsConjugation f i t b' d' →
              (GroupTheory.twistClass s (κ z) = GroupTheory.twistClass s (κ z') ↔
                ∃ (y : T) (h : H), y * z * (σ y)⁻¹ = z' ∧ t y * b = b' * i h ∧
                  ∀ a, d' a = h * d a * h⁻¹)

end Langlands.Ngo.Counting
