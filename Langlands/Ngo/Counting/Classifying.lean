import Langlands.Ngo.Counting.TwistedPoint
import Mathlib.Algebra.Module.PUnit
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WeilConjectures.Mathlib.FieldTheory.Finite.Basic

/-! # Twisted masses of classifying groupoids -/

open CategoryTheory Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u w

/-- Twisted points of the quotient of a point. -/
abbrev Classifying {P : Type u} [Group P] (σ : P ≃* P) :=
  TwistedGroupoid σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl)

/-- Finite group and multiplicative group examples of the automorphism denominator. -/
def ClassifyingStatement : Prop :=
  (∀ (P : Type u) [Group P] [Finite P] (σ : P ≃* P),
    ∃ h : IsFinite (Classifying σ),
      ∀ (K : Type w) [Field K] [CharZero K] (χ : P →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
        let a := twistWeight σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl) χ hχ
        (χ = 1 → weightedCard h a = 1) ∧ (χ ≠ 1 → weightedCard h a = 0)) ∧
  ∀ (k : Type u) [Field k] [Finite k],
    let σ := Units.mapEquiv (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toMulEquiv
    (∀ x y : Classifying σ, Nonempty (x ≅ y)) ∧
    (∀ x : Classifying σ,
      (∃ e : kˣ ≃* Aut x, ∀ t, (Aut.isoEquiv (e t)).hom.hom =
        Units.map (algebraMap k (AlgebraicClosure k)).toMonoidHom t) ∧
      Nat.card (x ⟶ x) = Nat.card k - 1) ∧
    ∃ h : IsFinite (Classifying σ), ∀ (K : Type w) [Field K] [CharZero K],
      weightedCard h (twistWeight σ (Equiv.refl PUnit.{1}) (fun _ _ => rfl)
        (1 : (AlgebraicClosure k)ˣ →* Kˣ) (fun _ => rfl)) = ((Nat.card k : K) - 1)⁻¹

end Langlands.Ngo.Counting
