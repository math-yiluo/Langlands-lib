import Langlands.GroupScheme.Loop.Framed
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Rigidity on the punctured disc -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- For an affine group there is at most one isomorphism of framed torsors
carrying the first frame to the second. -/
def RigidityStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [IsAffineHom G.X.hom] {A : CommAlgCat.{u} k} (x y : Framed G A)
    (f g : FppfTorsor.Hom x.P y.P),
    x.frame ≫ f.iso.hom = y.frame → x.frame ≫ g.iso.hom = y.frame → f = g

end Langlands.GroupScheme.Loop
