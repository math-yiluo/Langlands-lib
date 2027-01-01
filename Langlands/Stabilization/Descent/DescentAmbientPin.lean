import Langlands.Stabilization.Descent.DescentGeometry

/-! # An ambient base on the torus of the parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricCoefficients

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- Stability refers to the pinned twist and the original Galois action
before multiplication by a Weyl cocycle. -/
def StableBase (A : MW.Frame L) (Q : A.T.Geom) (b : Q.P.Base) : Prop :=
  (∀ j, Q.σ j ∈ b.support ↔ j ∈ b.support) ∧
  ∀ σ a, Q.galOrbit σ a ∈ Q.orbitOf '' b.support ↔ a ∈ Q.orbitOf '' b.support

end DescentGeometry

/-- Existence on the given framed torus and the dimension formula for
any base using the actual simply connected group in the triplet. -/
def DescentAmbientPinStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    (A : MW.Frame L) (Q : A.T.Geom),
    (∃ b : Q.P.Base, DescentGeometry.StableBase A Q b) ∧
    ∀ (X : Triplet F) (_ : TwistedInnerForm X.twist L) (b : Q.P.Base),
      X.dimSC = Nat.card A.T.OrbitRoot + Nat.card (Q.orbitOf '' b.support)

end Langlands.Stabilization.Descent
