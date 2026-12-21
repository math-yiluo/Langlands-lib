import Langlands.Ngo.Counting.FrobeniusModel
import Langlands.Ngo.Counting.TwistedPoint
import Langlands.Group.TwistedCoset

/-! # Rational cosets of a twisted fixed locus -/

namespace Langlands.Ngo.Counting

universe u v w r

/-- Rational cosets with a representative satisfying the translated orbit test. -/
def translatedLocus {H : Type u} [Group H] {G : Type v} [Group G]
    (i : H →* G) (K : Subgroup H) (b : G) (R : G → Prop) : Set (H ⧸ K) :=
  {q | ∃ h, QuotientGroup.mk h = q ∧ R (b * i h)}

/-- The rational coset description for a fixed twist, including its arrow relation. -/
def HasRationalCosets {H : Type u} [Group H] {G : Type v} [Group G]
    (i : H →* G) (K : Subgroup H) (ρ : G ≃* G) (U : Subgroup G)
    {P : Type w} [Group P] {X : Type r} [MulAction P X]
    (δ : X ≃ X) (D : X → G ⧸ U) (R : G → Prop) (p : P) (j : G) : Prop :=
  (∀ m : FixedTwist p δ, ∃ g, D m.val = QuotientGroup.mk g ∧ j * ρ g = g ∧
    ∀ g', D m.val = QuotientGroup.mk g' → j * ρ g' = g' → ∃! k : K, g * i k.val = g') ∧
  ∀ b, j * ρ b = b →
    ∃ e : FixedTwist p δ ≃ ↥(translatedLocus i K b R),
      (∀ m h, (e m).val = QuotientGroup.mk h ↔ D m.val = QuotientGroup.mk (b * i h)) ∧
      (∀ h, QuotientGroup.mk h ∈ translatedLocus i K b R ↔ R (b * i h)) ∧
      ∀ (a : P) (d : H) (t : G), t * b = b * i d → (∀ x, D (a • x) = t • D x) →
        ∀ m n, a • m.val = n.val ↔ d • (e m).val = (e n).val

/-- The ambient Lang equation and exact image criterion suffice to identify
fixed twists with translated rational cosets. -/
def RationalTwistedCosetsStatement : Prop :=
  ∀ {H : Type u} [Group H] {G : Type v} [Group G]
    (i : H →* G) (K : Subgroup H) (ρ : G ≃* G) (U : Subgroup G),
    IsFrobeniusModel i K ρ U →
    ∀ {P : Type w} [Group P] {X : Type r} [MulAction P X]
      (δ : X ≃ X) (D : X → G ⧸ U) (R : G → Prop), Function.Injective D →
      (∀ g, (∃ m, D m = QuotientGroup.mk g) ↔ R g) →
      (∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g)) →
      ∀ (p : P) (j : G), (∀ m, D (p • m) = j • D m) →
        HasRationalCosets i K ρ U δ D R p j

end Langlands.Ngo.Counting
