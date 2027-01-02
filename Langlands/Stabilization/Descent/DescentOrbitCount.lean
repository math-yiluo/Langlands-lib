import Langlands.Stabilization.Descent.DescentFullConfiguration
import Langlands.Stabilization.Descent.DescentReturn
import Langlands.Stabilization.Descent.DescentRootCount

/-! # Counting absolute roots at equality -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentGeometry

/-- Lower bounds on signed roots suffice for full orbit coverage in a
saturated reduction. -/
def DescentOrbitCountStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i) (a : ℚ) (k : Kind),
    W.Realized → D.Valid → D.ReturnBounds → 0 < a → Numbered T i a k →
    EnoughRoots (rootCount T i) a k →
    D.R.Saturated k A.X.dimSC → FullConfiguration W

end Langlands.Stabilization.Descent
