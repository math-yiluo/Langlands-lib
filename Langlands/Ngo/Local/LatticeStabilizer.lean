import Langlands.Ngo.Counting.LatticeGroup

/-! # A component lattice criterion for geometric stabilizers -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local

/-- For a locally finite type commutative group over a finite field, boundedness
of the components of point stabilizers detects quasi-compactness of geometric
stabilizers. In the presence of a lattice this is equivalent to freeness of
its action on geometric points. -/
def LatticeStabilizerStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (CommRingCat.of k)))
    (a : SchemeAction G.toGrp X),
    letI := geometricAction k G a
    (HasQuasiCompactGeometricStabilizers k G a ↔
      ∀ x : RingPoint k X (AlgebraicClosure k),
        Set.Finite (componentProjection k G '' {g : geometricPoints k G | g • x = x})) ∧
    ∀ L : Subgroup (geometricPoints k G), IsMulTorsionFree L →
      (L.map (componentProjection k G)).FiniteIndex →
      (HasQuasiCompactGeometricStabilizers k G a ↔
        ∀ (x : RingPoint k X (AlgebraicClosure k)) (d : L), d.val • x = x → d = 1)

end Langlands.Ngo.Local
