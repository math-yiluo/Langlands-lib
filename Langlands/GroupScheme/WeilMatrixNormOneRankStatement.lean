import Langlands.GroupScheme.CentralSimpleNormOne
import Langlands.GroupScheme.Rational.AffineWeilSplitRankStatement
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Quasi-split Weil restrictions of split norm-one groups -/

universe u
namespace Langlands.GroupScheme
open CentralSimpleUnits

/-- The Weil restriction of the norm-one group of a matrix algebra along a
finite separable field extension is quasi-split and has split rank one less
than the matrix size. -/
def WeilMatrixNormOneRankStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    [Algebra.IsSeparable k E] (n : ℕ) [NeZero n],
    let Q := AffineWeil.groupScheme k E (normOne E (Matrix (Fin n) (Fin n) E))
    IsQuasiSplit Q ∧ splitRank Q = ((n - 1 : ℕ) : ℕ∞)

end Langlands.GroupScheme
