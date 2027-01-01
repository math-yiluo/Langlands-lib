import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Quasi-splitness and split rank of finite products -/

universe u
open AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A finite product of quasi-split groups is quasi-split and its split rank
is the sum of the split ranks of its factors, including for the empty family. -/
def QuasiSplitPiRankStatement : Prop :=
  ∀ {k : Type u} [Field k] {I : Type u} [Fintype I]
    (C : I → GroupScheme (Spec (CommRingCat.of k))),
    (∀ t, IsQuasiSplit (C t)) →
    IsQuasiSplit (pi C) ∧ splitRank (pi C) = ∑ t, splitRank (C t)

end Langlands.GroupScheme
