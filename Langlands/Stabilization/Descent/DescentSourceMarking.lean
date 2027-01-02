import Langlands.Stabilization.Descent.DescentFits
import Langlands.Stabilization.Descent.ParticularCentre
import Langlands.Stabilization.Descent.DescentSourceNorm
import Langlands.Stabilization.Descent.DescentSourceTransport

/-! # Source marking at saturation in MW III.6.2 -/

set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters TwistedElliptic PrenormParameters
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentGeometry DescentStrict

/-- The saturated cycle on a particular row gives the marking of the original
pair, all source norm equations, and the same central fixed coordinate on its
entire stable class. -/
def DescentSourceMarkingStatement : Prop :=
  DescentFitsStatement → ParticularCentreStatement →
  DescentSourceNormStatement → DescentSourceTransportStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i) (k : Kind),
    W.Realized → D.Valid → A.X.Particular → Profile (scales T i) k → 0 < k.cost →
    D.R.Saturated k A.X.dimSC →
    Marked p ∧
    (∀ a : W.frame.T.OrbitRoot,
      GeometricRoot.value a.normRoot (W.frame.T.conorm W.t) = 1) ∧
    Marked W.raw ∧ FixedOrigin P.source p.mu ∧
    ∀ q : Pair P.source, q.classOf = p.classOf → q.mu = p.mu ∧ Marked q

end Langlands.Stabilization.Descent
