import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Weyl stabilizers of full lists of toral coefficients -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- Every root has a nonzero coefficient somewhere in the list. -/
def DetectsRoots {D : BasedDatum} {k : Type*} [Field k] (l : ToralLabel D k) : Prop :=
  ∀ i, ∃ z ∈ l, z.2 (D.datum.root i) ≠ 0

/-- Either exhaustion condition implies detection. Detection suffices for
freeness when the Weyl order is invertible in the coefficient field. -/
def LabelFreenessStatement.{s} {D : BasedDatum} {k : Type*} [Field k]
    (l : ToralLabel D k) : Prop :=
  (∀ {K : Type s} [Field K] (P : GradedField K k) (X : ToralPoint D K),
    ToralSteps P Set.univ X l → DetectsRoots l) ∧
  (ToralAdmissible l → DetectsRoots l) ∧
  (IsUnit (Nat.card D.datum.weylGroup : k) → DetectsRoots l →
    ∀ S : Set D.I, Function.Injective (fun w : leviWeyl D S => weylLabel w.val l))

end Langlands.Endoscopy.Weighted
