import Langlands.Endoscopy.LocalDuality.EllipticWeylTwist
import Langlands.Endoscopy.LocalDuality.ScTorusRootDatum
import Langlands.Endoscopy.LocalDuality.WeylTwistRealization

/-! # Elliptic maximal tori from realized elliptic Weyl twists -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- The root datum of the simply connected preimage torus, the realization of Weyl twists by
maximal tori and the existence of an elliptic Weyl twist together give an elliptic maximal torus
of every quasi-split group over a nonarchimedean local field. -/
def LocalEllipticTorusReductionStatement : Prop :=
  ScTorusRootDatumStatement.{u} → WeylTwistRealizationStatement.{u} →
    EllipticWeylTwistStatement.{u} → LocalEllipticTorusStatement.{u}

end Langlands.Endoscopy.LocalDuality
