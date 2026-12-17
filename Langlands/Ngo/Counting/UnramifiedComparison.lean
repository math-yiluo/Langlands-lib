import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # From Galois classes to local twists -/

namespace Langlands.Ngo.Counting

open Function GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r

/-- Each locally constant cocycle restricts to a coboundary on inertia. -/
def TrivialOnInertia {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ)
    (A : Type v) [CommGroup A] [MulDistribMulAction Γ A] : Prop :=
  ∀ z : Cocycle Γ A, IsLocallyConstant z.val →
    ∃ b : A, ∀ i : I, z.val i.val = b * (i.val • b)⁻¹

/-- Characterize the comparison by evaluation after any change of cochain
trivializing the restriction to inertia. -/
def IsFrobeniusComparison {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (I : Subgroup Γ) (F : Γ) {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
    {T : Type w} [CommGroup T] (j : fixedGroup I A →* T)
    {P : Type r} [CommGroup P] (s : P ≃* P) (φ : T →* P)
    (e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s)) : Prop :=
  ∀ (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) (b : A),
    (∀ i : I, z.val i.val = b * (i.val • b)⁻¹) →
    ∀ a : fixedGroup I A, a.val = b⁻¹ * z.val F * (F • b) →
      (e (lcClass z hz)).val = twistClass s (φ (j a))

/-- The local cohomological comparison for inertia invariants identified with
periodic loop points, under inertia triviality and the integral Lang equations. -/
def UnramifiedComparisonStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (I : Subgroup Γ) [I.Normal] (F : Γ), IsFrobeniusLift I F →
    ∀ (A : Type v) [CommGroup A] [MulDistribMulAction Γ A],
      (∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a)) → TrivialOnInertia I A →
      let U := fixedGroup I A
      ∀ (ρ : U ≃* U), (∀ a, (ρ a).val = F • a.val) →
        ∀ (T : Type w) [CommGroup T] (σ : T ≃* T) (j : U →* T),
          Injective j → (∀ a, j (ρ a) = σ (j a)) →
          (∀ t, ∀ n : ℕ, 0 < n → IsPeriodicPt σ n t → ∃ a, j a = t) →
          ∀ (P : Type r) [CommGroup P] (s : P ≃* P) (φ : T →* P),
            Surjective φ → (∀ a, φ (σ a) = s (φ a)) →
            (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
            (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * σ^[n] d = d) →
            ∃! e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s),
              IsFrobeniusComparison I F j s φ e

end Langlands.Ngo.Counting
