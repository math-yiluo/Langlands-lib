import Langlands.Stabilization.Descent.DescentGeometry
import Langlands.Stabilization.Descent.DescentDualDatum

/-! # Dual norms from a full subsystem in MW III.6.2 -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentGeometry
open Endoscopy.Nonstandard Nonstandard

/-- If absolute lifts of the first subsystem exhaust the ambient roots up to
powers of the twist, every root has type 1 and the dual orbit norms are trivial. -/
def DescentDualNormsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T), W.Realized →
    (∀ a, ∃ j, ∃ n : ℤ, (W.twist ^ n) (W.ambient j) = a) →
    (∀ a : W.frame.T.OrbitRoot, ¬a.toRoot.Long ∧ ¬a.toRoot.Short) ∧
      DescentDualDatum.Norms W.frame.T W.s

end Langlands.Stabilization.Descent
