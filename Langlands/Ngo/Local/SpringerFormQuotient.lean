import Langlands.Ngo.Local.SpringerGroundQuotient
import Langlands.GroupScheme.Loop.SectionSymmetry
import Langlands.GroupScheme.Loop.SpringerClosed

/-! # Counting quotients of forms of affine Springer actions -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3200000 in
/-- A disc with a geometric identification of its action with a split
Springer action admits reductions and a proper counting quotient. -/
def SpringerFormQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    let K := AlgebraicClosure k
    ∀ (d : DiscParameter K p), GenericRegular p d →
    ∀ {S : Scheme.{u}} {H : GroupScheme S} {V C : Over S} [IsAffineHom V.hom]
      {b' : SchemeAction H V} {χ' : V ⟶ C} {ε' : C ⟶ V} {W : V.left.Opens}
      (q : SectionSymmetry b' χ' ε' W) {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
      (a : Over.mk r ⟶ C), IsReductive ((baseChange r).obj H) →
    Nonempty (Picard.ActionIso (c.action d) ((q.action (k := CommRingCat.of k) a).whisker
      (SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of k) K)))) →
    let Z := SpringerDatum.specialize (k := CommRingCat.of k) b' r (a ≫ ε') W
    IsClosedImmersionOnAffines Z.fibre.ι ∧
    ∃ (N : IndSchemePresentation Z.fibre.toFunctor)
      (M : IndSchemePresentation (q.picard (k := CommRingCat.of k) a ⋙ forget CommGrpCat))
      (U : N.Reduction) (R : M.Reduction) (_g : GrpObj R.X) (h : IsCommMonObj R.X),
      let J : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := Grp.mk R.X, comm := h }
      letI : LocallyOfFiniteType J.X.hom := R.finiteType
      ∃ α : SchemeAction J.toGrp U.X,
        N.Projective ∧ N.FiniteType ∧ M.FiniteType ∧ IsSeparated U.X.hom ∧
        (∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V], Function.Bijective (U.points V)) ∧
        (∀ V : CommAlgCat.{u} k, ∃ e : affinePoints J.toGrp V →*
            (q.picard (k := CommRingCat.of k) a).obj V,
          (∀ j, e j = R.points V j) ∧ (_root_.IsReduced V → Function.Bijective e) ∧
          ∀ j x, U.points V (α.act j x) =
            ((q.action (k := CommRingCat.of k) a).action V).smul (e j) (U.points V x)) ∧
        Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
        HasFiniteTypeLatticeQuotients k J α ∧
        ∃ (L : DiscreteSubgroup k J) (Y : Over (Spec (CommRingCat.of k))) (π : U.X ⟶ Y),
          IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
            L.points ∧ IsReduced Y.left ∧ IsProper Y.hom ∧ IsOrbitQuotient L α π ∧
          Etale π.left ∧ Surjective π.left

end Langlands.Ngo.Local
