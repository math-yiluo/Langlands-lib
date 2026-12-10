import Langlands.BaseChange.Unitary.SimilitudeSplitRegularFundamentalLemmaStatement
import Langlands.BaseChange.Unitary.SimilitudeSplitSatakeReduction

/-! # The split unit identity and the regular implication from product Satake evaluation -/

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The split regular unit identity, together with the split regular spherical identity
under the normalized product Satake evaluation in the given rank. -/
def UnramifiedSimilitudeSplitRegularFromSatake : Prop :=
  (∀ (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n), D.IsSplit →
    RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit) ∧
  ((∀ (k : ℕ), n = k + 1 →
      ∀ (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F (k + 1))
        (P : D.base.SplitCoefficients),
        D.SplitSatakeComparison P (D.extension.cycle D.cyclic)) →
    UnramifiedSimilitudeSplitRegularFundamentalLemma.{u, v, z, w, a, b}
      (F := F) (n := n))

end Langlands.BaseChange.Unitary
