import Langlands.Ngo.Counting.TwistedClass

/-! # Passage to a finite quotient of the acting group on twisted points -/

namespace Langlands.Ngo.Counting

open GroupTheory GroupoidCardinality

universe u v i w

/-- Comparison of twisted masses through a finite kernel acting trivially on
points. Non-descending characters have zero mass. -/
def FiniteKernelMassStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (Q : Type v) [CommGroup Q] (π : P →* Q),
    Function.Surjective π → ∀ [Finite π.ker] (s : P ≃* P) (t : Q ≃* Q),
    (∀ p, π (s p) = t (π p)) →
    ∀ (M : Type i) [MulAction P M] [MulAction Q M] (τ : M ≃ M)
      (hs : ∀ p m, τ (p • m) = s p • τ m) (ht : ∀ q m, τ (q • m) = t q • τ m),
      (∀ (p : P) (m : M), p • m = π p • m) →
      ∀ (h : GroupoidCardinality.IsFinite (TwistedGroupoid s τ hs))
        (cl : Weight (TwistedGroupoid s τ hs) (CommGroup.torsion (TwistCoinvariants s))),
        (∀ z, (cl.val z).val = twistClass s z.back.twist) →
        ∃ (h' : GroupoidCardinality.IsFinite (TwistedGroupoid t τ ht))
          (cl' : Weight (TwistedGroupoid t τ ht) (CommGroup.torsion (TwistCoinvariants t)))
          (ρ : CommGroup.torsion (TwistCoinvariants s) →* CommGroup.torsion (TwistCoinvariants t)),
          (∀ z, (cl'.val z).val = twistClass t z.back.twist) ∧ Function.Surjective ρ ∧
          (∀ a p, a.val = twistClass s p → (ρ a).val = twistClass t (π p)) ∧
          ∀ (K : Type w) [Field K] [CharZero K],
            (∀ χ : CommGroup.torsion (TwistCoinvariants t) →* Kˣ,
              weightedCard h (classWeight cl (χ.comp ρ)) = weightedCard h' (classWeight cl' χ)) ∧
            ∀ κ : CommGroup.torsion (TwistCoinvariants s) →* Kˣ,
              (¬ ∃ χ : CommGroup.torsion (TwistCoinvariants t) →* Kˣ, χ.comp ρ = κ) →
              weightedCard h (classWeight cl κ) = 0

end Langlands.Ngo.Counting
