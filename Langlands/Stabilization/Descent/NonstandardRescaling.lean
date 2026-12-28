import Langlands.Stabilization.Descent.NonstandardAtPlace
import Langlands.Stabilization.Descent.NonstandardBound

/-! # Rational dilations of nonstandard triples in fixed chambers -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Endoscopy.Weighted Endoscopy.Nonstandard Local

/-- Scaling the two adjoint rational maps by the same number while
keeping the chosen positive systems and the root bijection. -/
structure Scaled {F K : Type} [Field F] [Field K] [Algebra F K]
    {A B : DiagramPinned F K} (T T' : Triple A B) (q : ℚ) : Prop where
  roots : T'.τ = T.τ
  factors : ∀ i, T'.b i = q * T.b i
  pull : ∀ x, T'.j.pull x = q • T.j.pull x
  push : ∀ y, T'.j.push y = q • T.j.push y

/-- The root data, regular stable classes, places and induction parameter
in the positive-scalar case of VI.5.7. -/
def NonstandardRescalingStatement : Prop :=
  ∀ q : ℚ, 0 < q →
    (∀ (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
      (A B : DiagramPinned F K) (T : Triple A B),
      (∃ T', Scaled T T' q) ∧
      ∀ T', Scaled T T' q → (∀ X, T'.lieMap X = (q : K) • T.lieMap X) ∧
        (∀ Y Z, T'.Corresponds Y Z ↔ ∃ W, T.Corresponds Y W ∧ (q : F) • W = Z)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T T' : Triple A B),
      Scaled T T' q → inductionBound T = inductionBound T' ∧
      (∀ V : Finset (Place F), (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
        IsScaleUnit v q) → (GoodPlaces T V ↔ GoodPlaces T' V)) ∧
      ∀ (v : Place F) (P Q : LocalPin v) (U U' : Triple P Q), Scaled U U' q →
        ∀ s : Specialization T U, ∃ s' : Specialization T' U',
          s'.embedding = s.embedding ∧ s'.first = s.first ∧ s'.second = s.second

end Langlands.Stabilization.Descent.Nonstandard
