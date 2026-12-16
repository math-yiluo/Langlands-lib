import Langlands.Endoscopy.StableOrbit
import Langlands.Group.TwistedCoset

/-! # Rational orbit representatives in the Frobenius description -/

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r

/-- Match the rational endpoints of the chosen transporters with Frobenius-fixed
points. The two geometric groups need only be compared on their rational groups
and through the orbit condition on the fixed points. -/
def RationalComparisonStatement : Prop :=
  ∀ (Γ : Type r) [Group Γ] (B : Type u) [Group B] [MulDistribMulAction Γ B]
    (X : Type v) [MulAction Γ X] [MulAction B X] (x : fixedPoints Γ X)
    (R : RationalClasses B x → Transporter B x), (∀ c, rationalClass B x (R c) = c) →
    ∀ (G : Type w) [Group G] (σ : G ≃* G) (Y : Type t) [MulAction G Y] (θ : Y ≃ Y),
    (∀ g y, θ (g • y) = σ g • θ y) →
    ∀ (E : fixedGroup Γ B ≃* rational σ) (f : fixedPoints Γ X ≃ {y : Y // θ y = y}),
    (∀ a : fixedGroup Γ B, ∀ p q : fixedPoints Γ X,
      a • p.val = q.val ↔ E a • (f p).val = (f q).val) →
    let y := (f x).val
    (∀ p : fixedPoints Γ X, p.val ∈ orbit B x.val ↔ (f p).val ∈ orbit G y) →
    ∃ (g : RationalClasses B x → G) (j : RationalClasses B x → stabilizer G y),
      (∀ c, g c • y = (f ⟨(R c).val • x.val, (R c).property⟩).val) ∧
      (∀ c, (g c)⁻¹ * σ (g c) = (j c).val) ∧
      ∀ a : G, a⁻¹ * σ a ∈ stabilizer G y →
        ∃! c, ∃ b : rational σ, b.val • (a • y) = g c • y

end Langlands.Ngo.Counting
