import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # The relative regular spherical fundamental lemma in all positive ranks -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The spherical input to the unitary chart comparison, uniform in the local field and rank. -/
def UniformSimilitudeRegularFundamentalLemma : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
      [IsNonarchimedeanLocalField F] (n : ℕ) [NeZero n],
    UnramifiedSimilitudeRegularFundamentalLemma.{0, 0, 0, 0, 0, 0, 0} (F := F) (n := n)

end Langlands.BaseChange.Unitary
