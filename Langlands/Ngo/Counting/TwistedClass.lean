import Langlands.Ngo.Counting.TwistedPoint
import Langlands.GroupTheory.TwistCoinvariants

/-! # The torsion class of a twisted point

The hypothesis on stabilizers applies element by element. In particular
it permits infinite stabilizers of geometric points.
-/

namespace Langlands.Ngo.Counting

open Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v w

/-- Evaluate a character on a class constant along arrows. -/
def classWeight {P : Type u} [CommGroup P] {M : Type v} [MulAction P M]
    {σ : P ≃* P} {τ : M ≃ M} {he : ∀ h m, τ (h • m) = σ h • τ m}
    (cl : Weight (TwistedGroupoid σ τ he) (CommGroup.torsion (TwistCoinvariants σ)))
    {K : Type w} [Field K] (κ : CommGroup.torsion (TwistCoinvariants σ) →* Kˣ) :
    Weight (TwistedGroupoid σ τ he) K where
  val x := κ (cl.val x)
  invariant f := by rw [cl.invariant f]

/-- The class of a twist belongs to the torsion in the coinvariants.
Every extension of a character from this torsion gives the same weight. -/
def TwistedClassStatement : Prop :=
  ∀ (P : Type u) [CommGroup P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m),
    (∀ m : M, ∃ n : ℕ, 0 < n ∧ (τ : M → M)^[n] m = m) →
    (∀ (m : M) (h : P), h • m = m → IsOfFinOrder h) →
    ∃ cl : Weight (TwistedGroupoid σ τ he) (CommGroup.torsion (TwistCoinvariants σ)),
      (∀ x, (cl.val x).val = twistClass σ x.back.twist) ∧
      ∀ (K : Type w) [Field K] (κ : CommGroup.torsion (TwistCoinvariants σ) →* Kˣ)
        (χ : TwistCoinvariants σ →* Kˣ), (∀ a, χ a.val = κ a) →
        ∃ hχ : ∀ p, χ (twistClass σ (σ p)) = χ (twistClass σ p),
          twistWeight σ τ he (χ.comp (twistClass σ)) hχ = classWeight cl κ

end Langlands.Ngo.Counting
