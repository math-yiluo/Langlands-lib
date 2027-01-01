import Langlands.Stabilization.Descent.DescentFullConfiguration
import Langlands.Stabilization.Descent.DescentCycles

/-! # Geometric restrictions on the subsystem in a simple cycle -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentGeometry

/-- The actual relative index counts the copies in the chosen cycle. At
saturation the signed first system meets every absolute twist orbit. -/
def DescentFitsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i) (k : Kind),
    W.Realized → D.Valid → Profile (scales T i) k → 0 < k.cost →
    Fits k D.R.host D.R.copies ∧ (D.R.Saturated k A.X.dimSC → FullConfiguration W)

end Langlands.Stabilization.Descent
