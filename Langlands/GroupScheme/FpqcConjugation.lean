import Langlands.GroupScheme.HomScheme.ConjugationMap
import Langlands.GroupScheme.LocalSubgroupConjugacy

/-! # Descent of conjugation between closed subgroup schemes -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- If two choices of a local conjugating point differ by a point of the
commutative source subgroup, conjugation descends to a unique isomorphism. -/
def FpqcConjugationStatement : Prop :=
  ∀ {S : Scheme.{u}} {G H K : GroupScheme S} [IsCommMonObj H.X]
    (i : H ⟶ G) (j : K ⟶ G), IsClosedSubgroup i → IsClosedSubgroup j →
    ∀ (U : Over S) [Flat U.hom] [Surjective U.hom] [QuasiCompact U.hom] (g : U ⟶ G.X),
      SubgroupFunctor.IsConjugatingPoint (SubgroupFunctor.range i) (SubgroupFunctor.range j) g →
      (∀ (V : Over S) (a b : V ⟶ U),
        (a ≫ g)⁻¹ * (b ≫ g) ∈ (SubgroupFunctor.range i).carrier V) →
      ∃! e : H ≅ K, (baseChange U.hom).map (e.hom ≫ j) = HomScheme.conjugationFamily i g

end Langlands.GroupScheme
