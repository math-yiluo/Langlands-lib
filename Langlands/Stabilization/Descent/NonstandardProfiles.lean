import Langlands.Stabilization.Descent.NonstandardDiagramWeights

/-! # Exhaustion of the simple scale patterns -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Every component has one of the five numerical profiles in III.6.1.
The maximum may count a component once at every vertex. -/
def NonstandardProfilesStatement : Prop :=
  ∀ (F : Type) [Field F] (A B : Pinned F) (T : Triple A B),
    (∀ i : Vertex B, ∃ k : Kind, Profile (scales T i) k) ∧
    ∃ k : Vertex B → Kind, (∀ i, Profile (scales T i) (k i)) ∧ Describes T k degree ∧
      inductionBound T = Finset.univ.sup fun i => degree i * (k i).cost

end Langlands.Stabilization.Descent.Nonstandard
