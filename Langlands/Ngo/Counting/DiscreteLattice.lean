import Langlands.Ngo.Counting.LatticeGroup

/-! # Realizing a Frobenius-stable lattice as a discrete subgroup scheme -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory

universe u

/-- A component lattice in geometric points comes from an étale subgroup
scheme over the finite field. Inclusions between discrete subgroups are
detected on geometric points. -/
def DiscreteLatticeStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom],
    (∀ A : Subgroup (geometricPoints k G),
      IsComponentLattice (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp) A →
      ∃ L : DiscreteSubgroup k G, L.points = A) ∧
    ∀ L' L : DiscreteSubgroup k G, L'.points ≤ L.points →
      ∃! i : L'.D ⟶ L.D, i ≫ L.incl = L'.incl

end Langlands.Ngo.Counting
