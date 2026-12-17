import Langlands.CategoryTheory.GroupoidCardinality
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Summing over finite fibres of a map of action groupoids -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe u v i j w

/-- A surjective change of acting group with finite kernel contributes the
order of that kernel to the denominator of the sum over a fibre. -/
def ActionFiberStatement : Prop :=
  ∀ (P : Type u) [Group P] (Q : Type v) [Group Q] (π : P →* Q),
    Function.Surjective π → ∀ [Finite π.ker]
      (X : Type i) [MulAction P X] (Y : Type j) [MulAction Q Y] (f : X → Y)
      [∀ y : Y, Fintype {x : X // f x = y}], (∀ p x, f (p • x) = π p • f x) →
      ∀ h : IsFinite (ActionCategory Q Y), ∃ h' : IsFinite (ActionCategory P X),
        ∀ (K : Type w) [Field K] [CharZero K] (a : Weight (ActionCategory P X) K)
          (b : Weight (ActionCategory Q Y) K),
          (∀ y : Y, (∑ x : {x : X // f x = y}, a.val (ActionCategory.objEquiv P X x.val)) =
            (Nat.card π.ker : K) * b.val (ActionCategory.objEquiv Q Y y)) →
          weightedCard h' a = weightedCard h b

end Langlands.GroupoidCardinality
