import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Split rank and quasi-splitness of a split torus centralizer -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A split torus centralizer in a connected reductive group has the same
split rank. It is quasi-split if the ambient group is quasi-split. -/
def SplitCentralizerRankStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))},
    IsConnectedReductive G →
    ∀ {S : CommGroupScheme (Spec (CommRingCat.of k))}, IsSplitTorus S.toGrp →
    ∀ (i : S.toGrp ⟶ G) {M : GroupScheme (Spec (CommRingCat.of k))} (j : M ⟶ G),
      (torusCentralizer i).IsRepresentedBy j →
      splitRank M = splitRank G ∧ (IsQuasiSplit G → IsQuasiSplit M)

end Langlands.GroupScheme
