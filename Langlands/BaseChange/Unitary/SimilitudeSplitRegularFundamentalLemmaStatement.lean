import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Langlands.BaseChange.Unitary.SimilitudeSplitCoefficients

/-! # The split clauses of the regular similitude fundamental lemma -/

set_option autoImplicit false

open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- Regular stable matching for spherical norm pairs and the two hyperspecial units
on the split coefficient branch. -/
def UnramifiedSimilitudeSplitRegularFundamentalLemma : Prop :=
  ∀ (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n), D.IsSplit →
    (∀ (f : SchwartzBruhat D.base.G) (φ : SchwartzBruhat D.upper.G),
      IsNormPair D f φ → RegularStableMatching D f φ) ∧
    RegularStableMatching D D.base.sphericalUnit D.upper.sphericalUnit

end Langlands.BaseChange.Unitary
