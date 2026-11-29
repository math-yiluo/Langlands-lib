import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProduct

/-! # Simply connected groups whose Dynkin diagram is a disjoint union of copies of `A₂` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open CategoryTheory.MonoidalCategory

namespace Langlands.GroupScheme

/-- The Dynkin diagram of the actual Tits index `d` is a disjoint union of copies of `A₂`
indexed by `J`: under a numbering of the vertices by `J × Fin 2`, the Cartan entry of two
vertices with the same first coordinate is the `A₂` entry of their second coordinates, and
the Cartan entry of two vertices with different first coordinates vanishes. -/
def TitsIndexData.IsTypeA2Power {k : Type u} [Field k]
    {X : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom] (d : TitsIndexData X) (J : Type u) : Prop :=
  ∃ e : d.Vertex ≃ J × Fin 2, ∀ a b,
    ((e a).1 = (e b).1 → d.cartan a b = CartanMatrix.A 2 (e a).2 (e b).2) ∧
    ((e a).1 ≠ (e b).1 → d.cartan a b = 0)

/-- The direct product of two simply connected groups over a field is simply connected. -/
def SimplyConnectedTensorStatement : Prop :=
  ∀ (k : Type u) [Field k] (H K : GroupScheme (Spec (CommRingCat.of k))),
    IsSimplyConnected H → IsSimplyConnected K → IsSimplyConnected (H ⊗ K)

/-- A simply connected group over a field whose absolute Dynkin diagram is a disjoint union of
copies of `A₂` is a finite product of Weil restrictions of simply connected absolutely
almost-simple groups of type `A₂`. -/
def SimplyConnectedTypeA2PowerWeilProductStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom], IsSimplyConnected X →
    ∀ (d : TitsIndexData X) (J : Type u), d.IsTypeA2Power J → Nonempty (TypeA2WeilProduct X)

/-- In a simply connected group over a field whose absolute Dynkin diagram is a disjoint union
of copies of `A₂`, every point of the centre, over every test scheme, has cube one. -/
def SimplyConnectedTypeA2PowerCenterCubeStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom X.X.hom]
    [LocallyOfFiniteType X.X.hom], IsSimplyConnected X →
    ∀ (d : TitsIndexData X) (J : Type u), d.IsTypeA2Power J →
    ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X.X), x ∈ (center X).carrier T → x ^ 3 = 1

end Langlands.GroupScheme
