import Langlands.Group.TwistedCoset
import Langlands.Ngo.Counting.TwistedPoint

/-! # Integral orbits of rational points in a geometric orbit -/

namespace Langlands.Ngo.Counting
open CategoryTheory MulAction TwistedCoset
universe u v w t

/-- Orbits of the fixed integral subgroup which meet the integral test inside
one geometric orbit at a fixed point of the coefficient action. -/
def integralOrbitClasses {G : Type u} [Group G] (σ : G ≃* G) (K : Subgroup G)
    {X : Type v} [MulAction G X] (δ : X → X) (x : X) (U : Set X) : Set (Set X) :=
  {S | ∃ y ∈ U, δ y = y ∧ y ∈ orbit G x ∧ S = orbit (integral σ K) y}

/-- The Lang equations on the ambient integral group and the kernel of the
stabilizer projection identify the full twisted skeleton with integral orbits. -/
def IntegralOrbitClassesStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (K : Subgroup G),
    (∀ k ∈ K, σ k ∈ K) → (∀ k ∈ K, ∃ a ∈ K, k * σ a = a) →
    ∀ (X : Type v) [MulAction G X] (δ : X → X) (x : X) (U : Set X),
    (∀ g y, δ (g • y) = σ g • δ y) → δ x = x →
    (∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) →
    ∀ (P : Type w) [Group P] (s : P ≃* P) (φ : stabilizer G x →* P),
    Function.Surjective φ → (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
    (∀ a ∈ φ.ker, ∀ j : stabilizer G x, Commute a j) →
    (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
    ∀ (M : Type t) [MulAction P M] (τ : M ≃ M) (hτ : ∀ a m, τ (a • m) = s a • τ m)
      (D : M ≃ ↥(locus K x U)),
    (∀ m g, (D m).val = QuotientGroup.mk g → (D (τ m)).val = QuotientGroup.mk (σ g)) →
    (∀ j m, (D (φ j • m)).val = j.val • (D m).val) →
    ∃ e : Skeleton (TwistedGroupoid s τ hτ) ≃ ↥(integralOrbitClasses σ K δ x U),
      ∀ (z : TwistedGroupoid s τ hτ) (j : stabilizer G x) (g : G),
        φ j = z.back.twist → (D z.back.point).val = QuotientGroup.mk g → j.val * σ g = g →
        (e (toSkeleton z)).val = orbit (integral σ K) (g⁻¹ • x)

end Langlands.Ngo.Counting
