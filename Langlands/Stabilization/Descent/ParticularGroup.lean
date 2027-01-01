import Langlands.Stabilization.Descent.ParticularHost
import Langlands.Stabilization.TwistedElliptic.StableConjugacy

/-! # The group and geometric centre of a particular host -/

set_option autoImplicit false
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients TwistedElliptic

/-- Simple connectedness and finiteness of the geometric centre on the group
of the original triplet. -/
def ParticularGroupStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} (_h : Host X),
    IsSimplyConnected X.group.G ∧ Finite (Subgroup.center (Geom X.group.G))

end Langlands.Stabilization.Descent.DescentGeometry
