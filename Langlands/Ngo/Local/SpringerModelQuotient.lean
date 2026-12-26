import Langlands.Ngo.Local.SpringerStableQuotient
import Langlands.Ngo.Local.SpringerReductionBaseChange
import Langlands.Ngo.Local.PicardModelIndex

/-! # Counting quotients from models of the local action -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3000000 in
/-- Comparison of the Springer and Picard functors with models over a finite
field gives the lattice quotient and the counting properties of the action. -/
def SpringerModelQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    let K := AlgebraicClosure k
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    let T := CommAlgCat.of (CommRingCat.of k) K
    let D := SmoothNormalizer.res T
    ∀ {F : CommAlgCat.{u} k ⥤ Type (u+1)}
      (N : IndSchemePresentation (k := CommRingCat.of k) F), N.Projective →
      ∀ (U : N.Reduction) (cmp : D ⋙ F ≅ (affineSpringer p b ε a).toFunctor)
        (J : CommGroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType J.X.hom]
        (α : SchemeAction J.toGrp U.X),
        let B := baseChanged k K J.toGrp
        let β := (rationalCoeffEquiv K B).symm.trans (baseChangeCoeffEquiv k K J.toGrp)
        ∀ ρ : ∀ (V : CommAlgCat.{u} K) [_root_.IsReduced V],
            (c.picard a).obj V →* B.affinePoints V,
          Function.Surjective (ρ A) →
          (∀ (V W : CommAlgCat.{u} K) [_root_.IsReduced V] [_root_.IsReduced W]
            (f : V ⟶ W) x, ρ W ((c.picard a).map f x) = B.affinePointMap f (ρ V x)) →
          letI := geometricAction k J α
          let z := fun x : RingPoint k U.X K =>
            cmp.hom.app A (F.map (SmoothNormalizer.toRes T A) (U.points T x))
          (∀ j x, z (β (ρ A j) • x) = ((c.action a).action A).smul j (z x)) →
          Function.Bijective z ∧ Function.Bijective (ρ A) ∧
          Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
          HasFiniteTypeLatticeQuotients k J α ∧
          ∃ (L : DiscreteSubgroup k J) (Y : Over (Spec (CommRingCat.of k))) (π : U.X ⟶ Y),
            IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
              L.points ∧ IsReduced Y.left ∧ IsProper Y.hom ∧ IsOrbitQuotient L α π ∧
            Etale π.left ∧ Surjective π.left

end Langlands.Ngo.Local
