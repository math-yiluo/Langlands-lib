import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.TorsorTwistPullback

/-! # Pulling back a frame to a new puncture -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor FppfTorsor.TwistBaseChange

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}
    {J : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

namespace Framed

/-- The natural map on punctures viewed over the first disc. -/
def punctureMap (f : A ⟶ B) :
    (Over.map (discSpecMap f).left).obj (Over.mk (puncture B).left) ⟶
      Over.mk (puncture A).left :=
  Over.homMk (puncturedSpecMap f).left (puncture_naturality f).symm

theorem point_frame (f : A ⟶ B) (x : Framed J A) :
    point (discSpecMap f).left x.P.X (Over.mk (puncture B).left) (x.map f).frame =
      punctureMap f ≫ x.frame := by
  apply Over.OverMorphism.ext
  exact map_frame_fst f x

end Framed

end Langlands.GroupScheme.Loop
