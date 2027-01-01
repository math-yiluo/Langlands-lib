import Langlands.Stabilization.Descent.GeometricCoefficients
import Langlands.Stabilization.TwistedElliptic.MatrixTwist
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylTwist

/-! # Torus positions of dual representatives under a change of Weyl coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open GroupScheme GeometricCoefficients TwistedElliptic GeometricRoot GaloisH1
open Elliptic Endoscopy.Parameter

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {X : Triplet F}
  {L : QuasiSplitChart F} {T : EndoscopicTorus L}

/-- A representative of the given quotient Weyl action on the full torus
and a compatible dual normalizer. The dual action uses the inverse map. -/
structure WeylPosition (X : Triplet F) (N : T.MatrixTwist X.L.n) (w : T.weyl) where
  n : Geom L.group
  carries : T.Carries T n w.val
  e : geometric T.R.T ≅ geometric T.R.T
  normalizes : T.choice.IsConjugationComparison (AlgebraicClosure F) T.choice
    ((geomEquiv L.group).symm n) e
  twist : e.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ e.hom
  quotient : ∀ a, w.val (T.conorm a) = T.conorm (WeylPoints.torusMulAut e a)
  y : ComplexGL X.L.n
  mem : y ∈ X.L.dual
  conjugates : ∀ z, y * N.j z * y⁻¹ = N.j (dualPullback T.choice T.choice e.inv z)
  correction : TorusDualPoints T.choice
  lift : y * N.lift * y⁻¹ = N.j correction * N.lift

namespace WeylPosition

variable {N : T.MatrixTwist X.L.n} {w : T.weyl} (r : WeylPosition X N w)

/-- Transport the torus factor multiplying the fixed lift. -/
def move (z : TorusDualPoints T.choice) : TorusDualPoints T.choice :=
  dualPullback T.choice T.choice r.e.inv z * r.correction

end WeylPosition
end DescentGeometry

open DescentGeometry

/-- Lift each quotient Weyl value to compatible geometric and dual actions,
choosing the identity over one. Apply these actions to the same global datum. -/
def DescentWeylPositionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F)
    {L : QuasiSplitChart F} (T : EndoscopicTorus L) (N : T.MatrixTwist X.L.n)
    (B : DualModel F L.group X.base.galoisL),
    T.Geometric → B.embed T.choice = N.j → N.lift = X.dualTwist →
    (∀ w : T.weyl, ∃ r : WeylPosition X N w,
      w = 1 → r.y = 1 ∧ ∀ z, r.move z = z) ∧
    ∀ (w : T.weyl) (r : WeylPosition X N w) (D : X.Datum)
      (x : ComplexGL X.L.n) (z : TorusDualPoints T.choice),
      x ∈ X.L.dual → x * D.datum.s * x⁻¹ = N.j z * N.lift →
      r.y * x ∈ X.L.dual ∧ (r.y * x) * D.datum.s * (r.y * x)⁻¹ = N.j (r.move z) * N.lift

end Langlands.Stabilization.Descent
