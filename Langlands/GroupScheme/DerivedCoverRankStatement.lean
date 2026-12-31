import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Split rank of a group in terms of its center and simply connected derived cover -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The split ranks of the full center and the simply connected derived cover
add up to the ambient split rank. Quasi-splitness passes to the cover. -/
def DerivedCoverRankStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C Z : GroupScheme (Spec (CommRingCat.of k))}
    {d : D ⟶ G} {p : C ⟶ D} {z : Z ⟶ G},
    IsSimplyConnectedDerivedCover d p → IsSchemeTheoreticCenter z →
      splitRank G = splitRank C + splitRank Z ∧ (IsQuasiSplit G → IsQuasiSplit C)

end Langlands.GroupScheme
