import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # Statement: quotients of algebraic groups by smooth normal closed subgroups -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Every smooth normal closed subgroup `N` of a group scheme `G` of finite type
over a field, affine or not, is the actual kernel of a smooth fppf homomorphism
onto a separated group scheme of finite type. -/
def SmoothNormalSubgroupQuotientExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] (G N : GroupScheme (Spec (CommRingCat.of k))) (i : N ⟶ G),
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom → Smooth N.X.hom →
    IsClosedSubgroup i → (SubgroupFunctor.range i).IsNormal →
      ∃ (Q : GroupScheme (Spec (CommRingCat.of k))) (q : G ⟶ Q),
        IsSeparated Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧
          Smooth q.hom.hom.left ∧
          RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q

end Langlands.GroupScheme
