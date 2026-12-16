import Langlands.Ngo.Counting.GeometricStabilizer
import Langlands.GroupScheme.SchemeActionQuotientSheaf

/-! # Represented quotients by discrete torsion-free subgroups -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology

universe u

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))

/-- A discrete torsion-free subgroup over the base field, allowing nontrivial
Galois action. No finite-index or quotient condition is included. -/
structure DiscreteSubgroup where
  D : GroupScheme (Spec (CommRingCat.of k))
  étale : Etale D.X.hom
  incl : D ⟶ G.toGrp
  mono : Mono incl.hom.hom
  torsionFree : IsMulTorsionFree (affinePoints D (CommAlgCat.of k (AlgebraicClosure k)))

variable {k G}

/-- The corresponding subgroup of geometric points. -/
noncomputable def DiscreteSubgroup.points (L : DiscreteSubgroup k G) :
    Subgroup (geometricPoints k G) :=
  (affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k))).range

/-- The indicated map represents the fppf sheaf quotient by the restricted action. -/
def IsOrbitQuotient (L : DiscreteSubgroup k G) {X Y : Over (Spec (CommRingCat.of k))}
    (a : SchemeAction G.toGrp X) (π : X ⟶ Y) : Prop :=
  IsFppfActionQuotient (a.restrict L.incl) ((schemeSheaf _).map π)

/-- The map of geometric points induced by a map of schemes over the field. -/
noncomputable def geometricMap (k : Type u) [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    (π : X ⟶ Y) (m : RingPoint k X (AlgebraicClosure k)) : RingPoint k Y (AlgebraicClosure k) :=
  m ≫ π

/-- The restricted action is free. A represented quotient is an étale cover,
and the geometric fibres are simply transitive under the discrete subgroup. -/
def LatticeOrbitStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G)
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X), HasQuasiCompactGeometricStabilizers k G a →
    letI := geometricAction k G a
    (∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
      Function.Injective (fun d : T ⟶ L.D.X => (a.restrict L.incl).act d x)) ∧
    ∀ (Y : Over (Spec (CommRingCat.of k))) (π : X ⟶ Y), IsOrbitQuotient L a π →
      Etale π.left ∧ Surjective π.left ∧ Function.Surjective (geometricMap k π) ∧
      ∀ m n, geometricMap k π m = geometricMap k π n ↔ ∃! d : L.points, d.val • m = n

end Langlands.Ngo.Counting
