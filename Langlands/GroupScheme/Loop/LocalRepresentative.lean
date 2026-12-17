import Langlands.GroupScheme.Loop.CosetMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Local loop representatives on a single coefficient cover -/

universe u

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme.Loop

/-- A framed disc torsor under a smooth affine group is given by a loop
after one faithfully flat extension of the coefficient algebra. -/
def LocalRepresentativeStatement : Prop :=
  ∀ {k : CommRingCat.{u}} (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {A : CommAlgCat.{u} k} (x : Grassmannian G A),
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      ∃ g : (loop G).obj B, mapGrassmannian G f x = Quotient.mk _ (ofLoop G g)

end Langlands.GroupScheme.Loop
