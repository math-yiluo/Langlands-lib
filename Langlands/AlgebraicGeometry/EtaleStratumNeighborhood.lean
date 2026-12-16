import Langlands.AlgebraicGeometry.EtaleRelationQuotient
import Langlands.Topology.FrontierStratification

/-!
# Small étale neighborhoods for a monotone labelling of strata

The unique nonempty closed fibre condition of Ngô §5.5.2 and its
consequence for the relations defining the local quotients.
-/

open AlgebraicGeometry CategoryTheory

universe u v

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

/-- The fibre of type `i` is the only nonempty closed label fibre in `U`. -/
def SmallOfType {X : Scheme.{u}} {I : Type v} (f : X → I) (U : X.Etale) (i : I) : Prop :=
  ∀ j : I, ({y : U.left | f (U.hom y) = j}.Nonempty ∧
    IsClosed {y : U.left | f (U.hom y) = j}) ↔ j = i

/-- Small neighborhoods cover, their types increase under restriction, and
the common relations on a small object are exactly those of its type. -/
def EtaleStratumNeighborhoodStatement : Prop :=
  ∀ (X : Scheme.{u}) (S : Topology.FrontierStratification X)
    (I : Type v) [PartialOrder I] (F : S.Index → I), Monotone F →
    let f := F ∘ S.label
    (∀ (U : X.Etale) (y : U.left), ∃ (V : X.Etale) (g : V ⟶ U),
      IsOpenImmersion g.left ∧ y ∈ Set.range g.left ∧ SmallOfType f V (f (U.hom y))) ∧
    (∀ (U : X.Etale) (i : I), SmallOfType f U i → ∀ y : U.left, i ≤ f (U.hom y)) ∧
    (∀ (U V : X.Etale) (_ : V ⟶ U) (i j : I),
      SmallOfType f U i → SmallOfType f V j → i ≤ j) ∧
    ∀ (M : Type u) [AddCommGroup M] (N : I → AddSubgroup M), Monotone N →
      OpenRelations (N ∘ f) ∧
      ∀ (U : X.Etale) (i : I), SmallOfType f U i → common (N ∘ f) U = N i

end Langlands.AlgebraicGeometry
