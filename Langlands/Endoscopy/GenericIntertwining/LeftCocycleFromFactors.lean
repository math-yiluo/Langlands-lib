import Langlands.Endoscopy.GenericIntertwining.LeftNormalized
import Langlands.Endoscopy.GenericIntertwining.LiftScalar

/-! # Normalized left translation from the scalar data of the parameter -/

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General LiftScalar

universe u v i r t x d

/-- Conditional form of the left translation identity in AGIKMS, Lemma A.6.1.
The scalar inputs concern the parameter and the two root systems. The map
`evalNegOne` evaluates the split central cocharacters at `-1`. -/
def LeftCocycleFromFactorsStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D E F : Parabolic G}
    {a : Lift D E} {b : Lift E F} {w : Lift D F} (p : LiftProduct a b w)
    {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M} {Q'' : LeviParabolic F.M}
    (h₁ : a.Transports Q Q') (h₂ : b.Transports Q' Q'') (h : w.Transports Q Q'')
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    {I : Type i} {R : Type r} {T : Type t} {X : Type x} {W : Type d}
    [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
    [AddCommGroup T] [AddCommGroup X] [AddCommGroup W]
    (A : Factors I R W) (C : Comparison I T X W) (evalNegOne : X → D.M),
    Compatible A C → p.z⁻¹ = evalNegOne C.x → (evalNegOne C.x) ^ 2 = 1 →
    (∀ y : X, ∀ v : V, π (evalNegOne y) v = ((C.character y).toMul : ℂ) • v) →
    p.LeftCocycle h₁ h₂ h π A.first A.second A.direct

end Langlands.Endoscopy.GenericIntertwining
