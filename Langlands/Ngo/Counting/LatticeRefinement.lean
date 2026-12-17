import Langlands.Ngo.Counting.LatticeOrbit
import Mathlib.GroupTheory.Index

/-! # Representability and finite étale maps for lattice refinements -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- A represented quotient by a discrete torsion-free group remains
representable after a finite-index refinement. The canonical comparison
from any such finer quotient is a finite étale surjection. -/
def LatticeRefinementStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (L' L : DiscreteSubgroup k G),
    L'.points ≤ L.points → (L'.points.subgroupOf L.points).FiniteIndex →
    ∀ (X Y : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
      (a : SchemeAction G.toGrp X) (π : X ⟶ Y),
      HasQuasiCompactGeometricStabilizers k G a → IsOrbitQuotient L a π →
      (∃ (Y' : Over (Spec (CommRingCat.of k))) (π' : X ⟶ Y'), IsOrbitQuotient L' a π') ∧
      ∀ (Y' : Over (Spec (CommRingCat.of k))) (π' : X ⟶ Y'), IsOrbitQuotient L' a π' →
        (∃! r : Y' ⟶ Y, π' ≫ r = π) ∧
        ∀ r : Y' ⟶ Y, π' ≫ r = π →
          IsFinite r.left ∧ Etale r.left ∧ Surjective r.left ∧
          (QuasiCompact Y.hom → QuasiCompact Y'.hom) ∧
          (LocallyOfFiniteType Y.hom → LocallyOfFiniteType Y'.hom) ∧
          (IsSeparated Y.hom → IsSeparated Y'.hom)

end Langlands.Ngo.Counting
