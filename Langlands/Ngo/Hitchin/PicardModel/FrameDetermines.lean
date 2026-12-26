import Langlands.Ngo.Hitchin.PicardModel.FrameNeighbourhood
import Langlands.Ngo.Hitchin.PicardModel.CongruenceTorsor

/-! # A common marked image determines the isomorphism class of a reduction -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Extend a section on a closed mark to an fppf cover of the base. -/
theorem extends_of_smooth {S Z : Scheme.{u}} (z : Z ⟶ S) [IsClosedImmersion z]
    (Y : Over S) [Smooth Y.hom] [Surjective Y.hom] (m : Over.mk z ⟶ Y) :
    Extends z m := by
  obtain ⟨W, w, p, hw, hs, hp, h⟩ := FrameCoordinates.extend_cover z Y.hom m.left (Over.w m)
  refine ⟨Over.mk w, inferInstanceAs (Flat w), inferInstanceAs (LocallyOfFinitePresentation w),
    hs, Over.homMk p hp, ?_⟩
  intro D g a
  exact Over.OverMorphism.ext (h g.left a.left ((Over.w g).trans (Over.w a).symm))

/-- A closed mark with unique congruence lifting detects isomorphisms of
reductions with a common marked image. -/
theorem determines {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
    (z : Z ⟶ X) [IsClosedImmersion z.left] {J K : CommGroupScheme X.left}
    [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : J ⟶ K)
    (h : Lifting z.left (CommGroupScheme.groupHom i).hom.hom) : MarkedReduction.Determines z i :=
  determines_of_extends z i h (fun Y _ _ m ↦ extends_of_smooth z.left Y m)

end Langlands.Ngo.Hitchin.CongruenceLift
