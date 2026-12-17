import Langlands.Ngo.Counting.UnramifiedComparison
import Mathlib.SetTheory.Cardinal.Finite

/-! # An order criterion for trivial restriction to inertia -/

namespace Langlands.Ngo.Counting

open Function GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w r

/-- With a finite first cohomology group and the periodic loop comparison,
restriction of all classes to inertia is trivial exactly when the number of
classes is bounded by the number of torsion twists. -/
def InertiaCriterionStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (I : Subgroup Γ) [I.Normal] (F : Γ), IsFrobeniusLift I F →
    ∀ (A : Type v) [CommGroup A] [MulDistribMulAction Γ A]
      [Finite (LocallyConstantH1 Γ A)],
      (∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a)) →
      let U := fixedGroup I A
      ∀ (ρ : U ≃* U), (∀ a, (ρ a).val = F • a.val) →
        ∀ (T : Type w) [CommGroup T] (σ : T ≃* T) (j : U →* T),
          Injective j → (∀ a, j (ρ a) = σ (j a)) →
          (∀ t, ∀ n : ℕ, 0 < n → IsPeriodicPt σ n t → ∃ a, j a = t) →
          ∀ (P : Type r) [CommGroup P] (s : P ≃* P) (φ : T →* P),
            Surjective φ → (∀ a, φ (σ a) = s (φ a)) →
            (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
            (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * σ^[n] d = d) →
            (TrivialOnInertia I A ↔ Nat.card (LocallyConstantH1 Γ A) ≤
              Nat.card (CommGroup.torsion (TwistCoinvariants s)))

end Langlands.Ngo.Counting
