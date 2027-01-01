import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.Endoscopy.Global.AuxiliaryCharacter

/-! # Elliptic data for the split adjoint group in degree two and for its torus -/

noncomputable section
namespace Langlands.Stabilization.Descent

open GeometricCoefficients

namespace PGL2Involution

/-- Split SL₂ in its defining representation with trivial twist and character. -/
def SplitDual (X : Triplet ℚ) : Prop :=
  X.dualTwist = 1 ∧ X.a = 1 ∧ X.L.n = 2 ∧
  ∀ x, x ∈ X.L.group ↔ x.1.val.det = 1

/-- The ordinary dual of the centralizer is commutative. -/
def TorusDual (X : Triplet ℚ) : Prop :=
  X.dualTwist = 1 ∧ X.a = 1 ∧
  ∀ g ∈ X.L.dual, ∀ h ∈ X.L.dual, Commute g h

end PGL2Involution

open PGL2Involution

/-- In these coordinates there is no smaller dual group among the elliptic data.
The ambient case includes detection of the globally specified cocycle from its local classes. -/
def PGL2EndoscopyStatement : Prop :=
  (∀ X : Triplet ℚ, SplitDual X → Nonempty X.base.WeilModel →
    ∀ D : X.Datum, D.cocycle = 1 ∧ (D.datum.IsElliptic → D.datum.dual = X.L.dual)) ∧
  (∀ X : Triplet ℚ, TorusDual X → ∀ D : X.Datum, D.datum.dual = X.L.dual)

end Langlands.Stabilization.Descent
