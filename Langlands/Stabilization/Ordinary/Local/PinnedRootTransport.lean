import Langlands.Endoscopy.Parameter.LocalGL

/-! # Extending the simple-root parametrizations for the inverse auxiliary embedding -/

open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- Transport of rank-one homomorphisms by normalizer representatives with
two-torsion errors, starting with simple-to-simple compatibility. The last
two conclusions give the Weyl and Weil sign comparisons in Arthur III §6. -/
def PinnedRootTransportStatement : Prop :=
  ∀ (H : Type u) [Group H] (T : Subgroup H), (∀ a ∈ T, ∀ b ∈ T, Commute a b) →
    ∀ (Ω : Type v) [Group Ω] (A : Type w) [MulAction Ω A] (D : Set A)
      (r : A → Ω) (n : Ω → H) (s : SL₂) (f : A → SL₂ →* H),
      (∀ a, ∃ b ∈ D, ∃ g : Ω, g • b = a) →
      (∀ g a, r (g • a) * g = g * r a) →
      (∀ g h, ∃ t ∈ T, t ^ 2 = 1 ∧ n g * n h = t * n (g * h)) →
      (∀ a ∈ D, f a s = n (r a)) →
      (∀ g a, a ∈ D → g • a ∈ D → ∀ k, n g * f a k * (n g)⁻¹ = f (g • a) k) →
      ∃ F : A → SL₂ →* H, (∀ a ∈ D, F a = f a) ∧
        (∀ a, ∃ b ∈ D, ∃ g : Ω, g • b = a ∧ ∀ k, F a k = n g * f b k * (n g)⁻¹) ∧
        (∀ g a, ∃ t ∈ T, t ^ 2 = 1 ∧
          ∀ k, n g * F a k * (n g)⁻¹ = t * F (g • a) k * t⁻¹) ∧
        (∀ a, F a s * (n (r a))⁻¹ ∈ T ∧ (F a s * (n (r a))⁻¹) ^ 2 = 1) ∧
        (∀ g a (m : H), (∀ k, m * F a k * m⁻¹ = F (g • a) k) →
          ∀ t : T, t.val = m * (n g)⁻¹ →
          ∀ χ : T →* ℂˣ,
            (∀ u : T, (∀ k, u.val * F (g • a) k * u.val⁻¹ = F (g • a) k) → χ u = 1) →
            χ t ^ 2 = 1)

end Langlands.Stabilization.Ordinary.Local
