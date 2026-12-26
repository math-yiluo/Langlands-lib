import Langlands.Ngo.Local.SpringerRationalQuotient

/-! # Reduced affine Springer actions and counting quotients over finite fields -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3200000 in
/-- A rational disc parameter gives reductions with a compatible action and
a proper reduced orbit scheme for a Frobenius-stable component lattice. -/
def SpringerGroundQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter k p, GenericRegular p a →
    ∃ (N : IndSchemePresentation (affineSpringer p b ε a).toFunctor)
      (M : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (U : N.Reduction) (R : M.Reduction) (_g : GrpObj R.X) (h : IsCommMonObj R.X),
      let J : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := Grp.mk R.X, comm := h }
      letI : LocallyOfFiniteType J.X.hom := R.finiteType
      ∃ α : SchemeAction J.toGrp U.X,
        N.Projective ∧ N.FiniteType ∧ M.FiniteType ∧ IsSeparated U.X.hom ∧
        (∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V], Function.Bijective (U.points V)) ∧
        (∀ V : CommAlgCat.{u} k, ∃ e : affinePoints J.toGrp V →* (c.picard a).obj V,
          (∀ j, e j = R.points V j) ∧ (_root_.IsReduced V → Function.Bijective e) ∧
          ∀ j x, U.points V (α.act j x) = ((c.action a).action V).smul (e j) (U.points V x)) ∧
        Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
        HasFiniteTypeLatticeQuotients k J α ∧
        ∃ (L : DiscreteSubgroup k J) (Y : Over (Spec (CommRingCat.of k))) (π : U.X ⟶ Y),
          IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
            L.points ∧ IsReduced Y.left ∧ IsProper Y.hom ∧ IsOrbitQuotient L α π ∧
          Etale π.left ∧ Surjective π.left

end Langlands.Ngo.Local
