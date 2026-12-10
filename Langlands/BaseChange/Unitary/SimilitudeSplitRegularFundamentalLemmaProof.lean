import Langlands.BaseChange.Unitary.SimilitudeSplitRegularFundamentalLemmaStatement
import Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

/-! # The split regular spherical and unit identities -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The regular spherical and unit fundamental lemmas for the split coefficient branch. -/
theorem unramifiedSimilitudeSplitRegularFundamentalLemma :
    UnramifiedSimilitudeSplitRegularFundamentalLemma.{u, v, z, w, a, b, r} (F := F) (n := n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro D hsplit
  obtain ⟨P⟩ := hsplit
  let A := D.extension.cycle D.cyclic
  exact ⟨fun _ _ h => D.regularFundamentalLemma_of_splitSatakeComparison P A
    (D.splitSatakeComparison P A) h, D.regularUnitFundamentalLemma_of_split P⟩

end Langlands.BaseChange.Unitary
