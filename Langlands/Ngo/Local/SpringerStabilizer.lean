import Langlands.Ngo.Local.AffineSpringerAction
import Langlands.Ngo.Counting.GeometricStabilizer

/-! # Stabilizers in finite-field models of affine Springer actions -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- A geometric comparison with the local Picard action having torsion kernel
on group points suffices for quasi-compactness of the scheme stabilizers. -/
def SpringerStabilizerStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p,
    let A := CommAlgCat.of K K
    ∀ (J : CommGroupScheme (Spec (CommRingCat.of k)))
      [LocallyOfFiniteType J.X.hom] [Group.FG (componentGroup k J)]
      (X : Over (Spec (CommRingCat.of k))) (α : SchemeAction J.toGrp X),
      letI := geometricAction k J α
      ∀ (j : geometricPoints k J →* (c.picard a).obj A)
        (z : RingPoint k X (AlgebraicClosure k) → (affineSpringer p b ε a).toFunctor.obj A),
        (∀ g, j g = 1 → IsOfFinOrder g) →
        (∀ g x, z (g • x) = ((c.action a).action A).smul (j g) (z x)) →
        HasQuasiCompactGeometricStabilizers k J α

end Langlands.Ngo.Local
