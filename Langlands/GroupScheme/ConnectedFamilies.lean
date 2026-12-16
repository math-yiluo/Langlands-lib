import Langlands.GroupScheme.AffinePoints
import Langlands.GroupScheme.SubgroupFunctor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Chains of connected families in a subgroup functor -/

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.GroupScheme.SubgroupFunctor

/-- Two ambient rational points occur in a single connected family in `F`. -/
def InConnectedFamily {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (F : SubgroupFunctor G) (x y : Lie.AffinePoints G k) : Prop :=
  ∃ (T : Over (Spec (CommRingCat.of k))) (_ : PreconnectedSpace T.left)
    (q : T ⟶ G.X), q ∈ F.carrier T ∧
    ∃ a b : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ T,
      a ≫ q = x ∧ b ≫ q = y

/-- A finite chain of connected families, allowing the empty chain. -/
abbrev JoinedByFamilies {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (F : SubgroupFunctor G) : Lie.AffinePoints G k → Lie.AffinePoints G k → Prop :=
  Relation.ReflTransGen F.InConnectedFamily

/-- A map into a represented subgroup hits every component if every rational
point of the subgroup can be joined to a point of the image. -/
def ConnectedFamiliesStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G H Z : GroupScheme (Spec (CommRingCat.of k))} [LocallyOfFiniteType H.X.hom]
    (F : SubgroupFunctor G) (i : H ⟶ G) (f : Z ⟶ H), F.IsRepresentedBy i →
    (∀ x : Lie.AffinePoints G k, x ∈ F.carrier _ →
      ∃ y : Lie.AffinePoints G k, y ∈ (range (f ≫ i)).carrier _ ∧ F.JoinedByFamilies x y) →
    Function.Surjective f.hom.hom.left.continuous.connectedComponentsMap

end Langlands.GroupScheme.SubgroupFunctor
