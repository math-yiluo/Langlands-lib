import Langlands.Stabilization.Descent.ParameterPlaces

/-! # Adjoint conjugacy of levels and stable classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open GroupScheme Global StableCorrespondence

/-- Semisimple stable classes meeting a rational subset of a twisted space. -/
def classesMeeting {k : Type} [Field k] [CharZero k] (B : Space k)
    (U : Set (rationalPoints B.group)) : Set B.Class :=
  {O | ∃ p : B.Point, p.val ∈ U ∧ (⟨_, Set.mem_range_self p⟩ : B.Class) = O}

namespace Input.Parameters.Outside

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {P : A.Parameters} (R : P.Outside)

/-- The outside level test with the parameter coordinates fixed. -/
def GoodAt (x : P.Param) (U : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    Set (rationalPoints (atCompletion A.X.space (.inr v)).group)) : Prop :=
  R.Good x ∧ ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    ∃ a : (atCompletion A.X.space (.inr v)).Point, a.val ∈ U v h ∧
      R.chi v ⟨_, Set.mem_range_self a⟩ = (R.restriction v).onStab x

end Input.Parameters.Outside

/-- The invariance of the level test used in VII.3.2 (4). -/
def AdjointClassesStatement : Prop :=
  (∀ (k : Type) [Field k] [CharZero k] (B : Space k) (U W : Set (rationalPoints B.group)),
    AdjointConjugate B U W → classesMeeting B U = classesMeeting B W) ∧
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A : Input F V)
    (P : A.Parameters) (R : P.Outside) (x : P.Param)
    (U : ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
      Set (rationalPoints (atCompletion A.X.space (.inr v)).group)),
    (∀ v h, AdjointConjugate (atCompletion A.X.space (.inr v)) (A.levelSet v h) (U v h)) →
    (R.GoodLevel x ↔ R.GoodAt x U)

end Langlands.Stabilization.Descent.GeometricCoefficients
