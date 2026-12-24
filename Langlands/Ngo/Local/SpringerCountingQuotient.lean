import Langlands.Ngo.Local.SpringerLatticeDescent
import Langlands.Ngo.Counting.FiniteQuotientComparison
import Langlands.AlgebraicGeometry.PointTopology.RingPointBaseChange

/-! # Lattice quotients for counting affine Springer points -/

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupTheory Langlands.Ngo.Counting

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2500000 in
/-- A Frobenius-stable component lattice whose translations agree with a
geometric Springer lift gives both finite type quotients for counting. -/
def SpringerCountingQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    let K := AlgebraicClosure k
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor),
      P.FiniteType → M.Projective →
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
        ∀ (R : M.Reduction) {F : CommAlgCat.{u} k ⥤ Type v}
          (N : IndSchemePresentation (k := CommRingCat.of k) F), N.Projective →
          ∀ (U : N.Reduction) (J : CommGroupScheme (Spec (CommRingCat.of k)))
            [LocallyOfFiniteType J.X.hom] (α : SchemeAction J.toGrp U.X)
            (e : ringBaseChange k K U.X ≅ R.X) (r : Λ →* geometricPoints k J),
            IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
              r.range →
            letI := geometricAction k J α
            let z := fun x : RingPoint k U.X K =>
              R.points A (ringPointBaseChangeEquiv k K K U.X x ≫ e.hom)
            (∀ i x, z (r i • x) = ((c.action a).action A).smul (l i) (z x)) →
            Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
              HasFiniteTypeLatticeQuotients k J α

end Langlands.Ngo.Local
