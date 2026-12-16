import Langlands.Ngo.Counting.SchemeAverage
import Langlands.GroupScheme.SchemeActionStabilizer
import Mathlib.GroupTheory.Torsion

/-! # Geometric stabilizers of a locally finite type commutative group -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology

universe u

/-- Quasi-compactness of each geometric fibre of the stabilizer scheme
over the indicated algebraic closure. -/
def HasQuasiCompactGeometricStabilizers (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (CommRingCat.of k))) {X : Over (Spec (CommRingCat.of k))}
    (a : SchemeAction G.toGrp X) : Prop :=
  ∀ x : RingPoint k X (AlgebraicClosure k),
    QuasiCompact (pullback.snd (ActionStabilizer.stabProj a).left x.left)

/-- The stabilizers meet only finitely many components, consist of torsion
points, and intersect any torsion-free subgroup trivially. -/
def GeometricStabilizerStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (CommRingCat.of k)))
    (a : SchemeAction G.toGrp X), HasQuasiCompactGeometricStabilizers k G a →
    letI := geometricAction k G a
    ∀ x : RingPoint k X (AlgebraicClosure k),
      Set.Finite (componentProjection k G '' {h : geometricPoints k G | h • x = x}) ∧
      (∀ h : geometricPoints k G, h • x = x → IsOfFinOrder h) ∧
      ∀ (L : Subgroup (geometricPoints k G)), IsMulTorsionFree L →
        ∀ h : L, h.val • x = x → h = 1

end Langlands.Ngo.Counting
