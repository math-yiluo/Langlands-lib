import Langlands.Group.TwistedCoset
import Langlands.Ngo.Counting.TwistedPoint

/-! # Points and arrows of a fixed twist on the integral locus -/

namespace Langlands.Ngo.Counting

open MulAction TwistedCoset

universe u v w t

/-- Forget that an element of the stabilizer is rational. -/
def includeStabilizer {G : Type u} [Group G] (σ : G ≃* G) {X : Type v} [MulAction G X]
    (x : X) : stabilizer (rational σ) x →* stabilizer G x where
  toFun a := ⟨a.val.val, a.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Two Lang surjectivity hypotheses allow the passage to rational cosets
and identify the transformations between them. -/
def TwistedLocusStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (K : Subgroup G)
    (hK : ∀ k ∈ K, σ k ∈ K), (∀ k ∈ K, ∃ a ∈ K, k * σ a = a) →
    ∀ (X : Type v) [MulAction G X] (x : X) (U : Set X),
    (∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) →
    ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (φ : stabilizer G x →* P),
    Function.Surjective φ →
    (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
    (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
    ∀ (M : Type t) [MulAction P M] (τ : M ≃ M) (D : M ≃ ↥(locus K x U)),
    (∀ m, (D (τ m)).val = twist σ K hK 1 (D m).val) →
    (∀ a m, (D (φ a • m)).val = a.val • (D m).val) →
    ∀ j : stabilizer G x, (∀ a : stabilizer G x, Commute j.val a.val) →
    ∀ b : G, j.val * σ b = b →
    let H := stabilizer (rational σ) x
    let J := stabilizer (rational σ) (b⁻¹ • x)
    ∃ (e : H ≃* J) (ρ : J →* P)
      (q : FixedTwist (φ j) τ ≃ ↥(locus (integral σ K) (b⁻¹ • x) U)),
      (∀ a : H, (e a).val.val = b⁻¹ * a.val.val * b) ∧
      (∀ a : H, ρ (e a) = φ (includeStabilizer σ x a)) ∧
      (∀ h : P, h ∈ ρ.range ↔ h * φ j * (s h)⁻¹ = φ j) ∧
      (∀ m, translateRational σ K b (q m).val = (D m.val).val) ∧
      ∀ (a : J) (m n : FixedTwist (φ j) τ),
        ρ a • m.val = n.val ↔ a.val • (q m).val = (q n).val

end Langlands.Ngo.Counting
