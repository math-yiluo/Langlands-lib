import Langlands.Ngo.Local.SpringerStableQuotient
import Langlands.GroupScheme.Loop.DiscScalars

/-! # Counting quotients at rational disc parameters -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3200000 in
/-- Base change of the action and counting quotients for the actual Springer
functor over a finite field with a rational disc parameter. -/
def SpringerRationalQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter k p, GenericRegular p a →
    let F := (affineSpringer p b ε a).toFunctor
    (∃ N : IndSchemePresentation F, N.Projective) ∧
    (∀ (L : Type u) [Field L] [Algebra k L],
      ∃ d : DiscParameter L p, d.left = DiscScalars.coeff k L ≫ a.left ∧ GenericRegular p d ∧
        Nonempty (Picard.ActionIso (c.action d)
          ((c.action a).whisker (SmoothNormalizer.res (CommAlgCat.of (CommRingCat.of k) L))))) ∧
    let T := CommAlgCat.of (CommRingCat.of k) (AlgebraicClosure k)
    ∀ N : IndSchemePresentation F, N.Projective →
      ∀ (U : N.Reduction) (J : CommGroupScheme (Spec (CommRingCat.of k)))
        [LocallyOfFiniteType J.X.hom] (α : SchemeAction J.toGrp U.X)
        (ρ : ∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V],
          (c.picard a).obj V →* affinePoints J.toGrp V),
        Function.Surjective (ρ T) →
        (∀ (V W : CommAlgCat.{u} k) [_root_.IsReduced V] [_root_.IsReduced W]
          (f : V ⟶ W) x, ρ W ((c.picard a).map f x) = affinePointMap J.toGrp f (ρ V x)) →
        (∀ j x, U.points T (α.act (ρ T j) x) = ((c.action a).action T).smul j (U.points T x)) →
        Function.Bijective (U.points T) ∧ Function.Bijective (ρ T) ∧
        Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
        HasFiniteTypeLatticeQuotients k J α ∧
        ∃ (L : DiscreteSubgroup k J) (Y : Over (Spec (CommRingCat.of k))) (π : U.X ⟶ Y),
          IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
            L.points ∧ IsReduced Y.left ∧ IsProper Y.hom ∧ IsOrbitQuotient L α π ∧
          Etale π.left ∧ Surjective π.left

end Langlands.Ngo.Local
