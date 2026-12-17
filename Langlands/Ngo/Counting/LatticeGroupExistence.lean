import Langlands.Ngo.Counting.LatticeGroup

/-! # Finite type group quotients by component lattices -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory

universe u

/-- A discrete subgroup with component lattice as geometric image has a
represented group quotient of finite type over the finite field. -/
def LatticeGroupExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G),
    IsComponentLattice (componentProjection k G) (geometricFrobeniusOnPoints k G.toGrp)
      L.points →
    ∃ (Q : CommGroupScheme (Spec (CommRingCat.of k))) (q : G.toGrp ⟶ Q.toGrp),
      LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L q

end Langlands.Ngo.Counting
