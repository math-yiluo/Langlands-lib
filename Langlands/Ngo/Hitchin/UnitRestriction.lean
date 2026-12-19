import Langlands.GroupScheme.Multiplicative
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceWeilRestrictionBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Units on a finite locally free cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

variable {X Y X' Y' : Scheme.{u}}

/-- The group `J` represents units on the cover, on all test schemes over `Y`. -/
structure UnitRestriction (p : X ⟶ Y) (J : CommGroupScheme Y) where
  points : ∀ T : Over Y, (T ⟶ J.X) ≃* Γ(((Over.pullback p).obj T).left, ⊤)ˣ
  natural : ∀ {T T' : Over Y} (a : T' ⟶ T) (x : T ⟶ J.X),
    points T' (a ≫ x) = Units.map ((Over.pullback p).map a).left.appTop.hom.toMonoidHom
      (points T x)

/-- The Weil restriction of the multiplicative group along a finite locally
free morphism is represented by a smooth affine commutative group scheme. -/
def UnitRestrictionStatement : Prop :=
  ∀ {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p],
    ∃ J : CommGroupScheme Y, IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ Nonempty (UnitRestriction p J)

namespace UnitRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {p : X ⟶ Y} {J : CommGroupScheme Y} (E : UnitRestriction p J)

/-- The same comparison as an adjunction on points with values in `𝔾ₘ`. -/
def gmPoints (T : Over Y) : (T ⟶ J.X) ≃* ((Over.pullback p).obj T ⟶ (Gm X).X) :=
  (E.points T).trans (Gm.pointsEquiv X _).symm

theorem gmPoints_naturality {T T' : Over Y} (a : T' ⟶ T) (x : T ⟶ J.X) :
    E.gmPoints T' (a ≫ x) = (Over.pullback p).map a ≫ E.gmPoints T x := by
  apply (Gm.pointsEquiv X _).injective
  rw [Gm.pointsEquiv_naturality]
  simp only [gmPoints, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, E.natural]

variable {b : Y' ⟶ Y} {q : X' ⟶ X} {p' : X' ⟶ Y'}

/-- Transport functions along the canonical comparison of the two pulled back tests. -/
private def testUnits (h : IsPullback q p' p b) (T : Over Y') :
    Γ(((Over.pullback p).obj ((Over.map b).obj T)).left, ⊤)ˣ ≃*
      Γ(((Over.pullback p').obj T).left, ⊤)ˣ :=
  Units.mapEquiv (CategoryTheory.Iso.commRingCatIsoToRingEquiv (Scheme.Γ.mapIso
    (((Over.forget X).mapIso (WeilRestrictionBaseChange.testIso h T)).op))).toMulEquiv

private theorem testUnits_naturality (h : IsPullback q p' p b) {T T' : Over Y'} (a : T' ⟶ T)
    (x : Γ(((Over.pullback p).obj ((Over.map b).obj T)).left, ⊤)ˣ) :
    testUnits h T' (Units.map ((Over.pullback p).map ((Over.map b).map a)).left.appTop.hom.toMonoidHom x) =
      Units.map ((Over.pullback p').map a).left.appTop.hom.toMonoidHom (testUnits h T x) := by
  apply Units.ext
  have w := congrArg (fun f => f.left) ((WeilRestrictionBaseChange.testNatIso h).hom.naturality a)
  exact congrArg (fun f => f.appTop.hom x.val) w.symm

/-- Representing units is stable under arbitrary cartesian base change. -/
def baseChange (h : IsPullback q p' p b) :
    UnitRestriction p' ((CommGroupScheme.baseChange b).obj J) where
  points T := ((baseChangePointsEquiv b J.toGrp T).trans (E.points _)).trans (testUnits h T)
  natural := by
    intro T T' a x
    let y := baseChangePointsEquiv b J.toGrp T x
    have w := congrArg (E.points _) (baseChangePointsEquiv_naturality b J.toGrp a x)
    exact (congrArg (testUnits h T') (w.trans (E.natural ((Over.map b).map a) y))).trans
      (testUnits_naturality h a (E.points _ y))

end UnitRestriction
end Langlands.Ngo.Hitchin
