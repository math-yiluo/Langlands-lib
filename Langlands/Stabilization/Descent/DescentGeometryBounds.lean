import Langlands.Stabilization.Descent.DescentWeak
import Langlands.Stabilization.Descent.NonstandardProfiles
import Langlands.Stabilization.Descent.DescentSourceMarking
import Langlands.Stabilization.Descent.ParticularFolding

/-! # From a realized descent row to the hypotheses for the dimension bounds -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters Endoscopy.Nonstandard
open Nonstandard DescentRank DescentStrict DescentGeometry PrenormParameters

/-- The weak input holds on every realized row. Particularity also gives
positive dimension and the identifications needed at saturation. -/
def DescentGeometryBoundsStatement : Prop :=
  NonstandardProfilesStatement → DescentCyclesStatement → DescentFitsStatement →
  ParticularHostStatement → ParticularCentreStatement → ParticularFoldingStatement →
  DescentSourceNormStatement → DescentSourceTransportStatement → DescentSourceMarkingStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T), W.Realized →
    Weak T A.X.dimSC ∧ (A.X.Particular → 0 < A.X.dimSC ∧ Geometry P p T)

end Langlands.Stabilization.Descent
