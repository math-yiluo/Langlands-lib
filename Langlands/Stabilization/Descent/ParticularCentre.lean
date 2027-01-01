import Langlands.Stabilization.Descent.ParameterCoordinates
import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # Central origins in the particular triplets of MW VII.3.3 -/

set_option autoImplicit false

namespace Langlands.Stabilization.Descent.PrenormParameters

open GeometricCoefficients StableParameters TwistedElliptic

/-- Every geometric origin in the framed coordinates of a particular triplet
has the whole fixed Weyl group as its connected-centralizer Weyl group. -/
def ParticularCentreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) {L : QuasiSplitChart F}
    {A : MW.Frame L} {D : TwistedInnerForm X.twist L} (M : Model A D),
    X.Particular → FullCentre M.coords


end Langlands.Stabilization.Descent.PrenormParameters
