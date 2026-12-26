import Langlands.Stabilization.Descent.ParameterPlaces

/-! # Local support of the invariant parameter coefficient -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients.Input.Parameters

open Global StableCorrespondence

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} (P : A.Parameters)

/-- VI.2.3 (6) on the global rational summands. -/
def RationalSupport : Prop :=
  ∀ C, P.coeff C ≠ 0 → ∃ a : A.Point,
    (⟨A.globalOrbit a, Set.mem_range_self a⟩ : A.GlobalClass) = C ∧ A.IntegralOutside a

namespace Outside

variable {P} (R : P.Outside)

/-- Localization of rational semisimple points and their stable parameters
at the omitted places. -/
def RationalPlaces : Prop :=
  ∀ (a : A.Point) (v : FinitePlace F), (Sum.inr v : Place F) ∉ V →
    ∃ p : (atCompletion A.X.space (.inr v)).Point,
      A.coord (.inr v) p.val = A.diagonal a (.inr v) ∧
      R.chi v ⟨_, Set.mem_range_self p⟩ =
        (R.restriction v).onStab (P.chi ⟨_, Set.mem_range_self a⟩)

/-- The local image condition of VII.3.7 (3), inside and outside `V`. -/
def Realized (x : P.Param) : Prop :=
  (∃ O, x ∈ P.fibre O) ∧
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
    (R.restriction v).onStab x ∈ Set.range (R.chi v)

/-- Intersection with the outside levels without a good reduction requirement. -/
def MeetsLevels (x : P.Param) : Prop :=
  ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    ∃ p : (atCompletion A.X.space (.inr v)).Point, p.val ∈ A.levelSet v h ∧
      R.chi v ⟨_, Set.mem_range_self p⟩ = (R.restriction v).onStab x

end Outside

/-- The invariant side of the level and local image tests of VII.3.7. -/
def ParameterSupportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (A : Input F V)
    (P : A.Parameters) (R : P.Outside),
    P.RationalSupport → P.RationalLocalization → R.RationalPlaces →
    ∀ x, (P.invariant x ≠ 0 → R.MeetsLevels x ∧ R.Realized x) ∧
      ((¬ R.Realized x ∨ (R.Good x ∧ ¬ R.GoodLevel x)) → P.invariant x = 0)

end Langlands.Stabilization.Descent.GeometricCoefficients.Input.Parameters
