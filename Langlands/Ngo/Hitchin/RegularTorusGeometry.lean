import Langlands.Ngo.Hitchin.RegularTorusChart
import Langlands.GroupScheme.Torus.FreeCharacterCoverTorus
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent

/-! # Splitting and geometric connectedness from a regular torus chart -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.RegularTorusChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {B : Scheme.{u}} {X : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J : CommGroupScheme C.left}
  {M : Type u} [AddCommGroup M] (H : RegularTorusChart rs π P J M)
  {V : Over C.left} (E : RegularTorusFrame rs π P V)

private def frame (Z : Over V.left) : RegularTorusFrame rs π P ((Over.map V.hom).obj Z) :=
  E.restrict (Over.homMk Z.hom rfl)

private lemma restrict_frame {Z Z' : Over V.left} (a : Z' ⟶ Z) :
    (frame E Z).restrict ((Over.map V.hom).map a) = frame E Z' := by
  simp only [frame, RegularTorusFrame.restrict, Over.map_map_left, Over.homMk_left,
    ← Category.assoc, Over.w]

/-- The chart over a frame identifies the pulled back group with the diagonalizable
scheme for the character lattice. -/
def splitIso : (GroupScheme.baseChange V.hom).obj J.toGrp ≅ diagonalizable V.left M :=
  isoOfPoints (fun Z => ((baseChangePointsEquiv V.hom J.toGrp Z).trans
    (H.ev (frame E Z))).trans (pointsEquiv V.left M Z).symm) (by
      intro Z Z' a x
      apply (pointsEquiv V.left M Z').injective
      rw [pointsEquiv_comp]
      simp only [MulEquiv.trans_apply]
      erw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply MonoidHom.ext
      intro m
      have w := H.natural (frame E Z) ((Over.map V.hom).map a)
        (baseChangePointsEquiv V.hom J.toGrp Z x) m.toAdd
      rw [restrict_frame] at w
      exact (congrArg (fun y => H.ev (frame E Z') y m)
        (baseChangePointsEquiv_naturality V.hom J.toGrp a x)).trans w)

variable [Module.Free ℤ M] [Module.Finite ℤ M]

include H

include E in
theorem isSplitTorus : IsSplitTorus ((GroupScheme.baseChange V.hom).obj J.toGrp) :=
  IsSplitTorus.of_iso (H.splitIso E) (isSplitTorus_diagonalizable _ _)

/-- It suffices to have one frame after a surjective base change of the regular open. -/
theorem geometricallyConnected_of_frame {Z : Scheme.{u}} (g : Z ⟶ rs)
    [Surjective g] (F : RegularTorusFrame rs π P (Over.mk (g ≫ rs.ι))) :
    GeometricallyConnected (J.X.hom ∣_ rs) := by
  have h : GeometricallyConnected (pullback.snd J.X.hom (g ≫ rs.ι)) :=
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun _K _ b =>
      ((H.isSplitTorus F).baseChange b).connectedSpace⟩
  have s := (IsPullback.of_hasPullback J.X.hom (g ≫ rs.ι)).of_right'
    (isPullback_morphismRestrict J.X.hom rs).flip
  exact Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_isPullback _ _ s

/-- A surjective cover by regular toral lifts and a surjective outer cover
supply the two entries of a frame simultaneously. -/
theorem geometricallyConnected [Surjective (π.left ∣_ rs)] [Surjective P.hom] :
    GeometricallyConnected (J.X.hom ∣_ rs) := by
  let i := (π.left ⁻¹ᵁ rs).ι
  let v := pullback.snd P.hom (i ≫ T.hom)
  let g := v ≫ (π.left ∣_ rs)
  have w : (v ≫ i) ≫ π.left = g ≫ rs.ι := by
    rw [Category.assoc, (isPullback_morphismRestrict π.left rs).w.symm]
    exact (Category.assoc _ _ _).symm
  refine H.geometricallyConnected_of_frame g ⟨v ≫ i, pullback.fst _ _, w, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (g x).property
  · change pullback.fst P.hom (i ≫ T.hom) ≫ P.hom = (g ≫ rs.ι) ≫ C.hom
    rw [pullback.condition, ← w, Category.assoc, Over.w, Category.assoc]

end Langlands.Ngo.Hitchin.RegularTorusChart
