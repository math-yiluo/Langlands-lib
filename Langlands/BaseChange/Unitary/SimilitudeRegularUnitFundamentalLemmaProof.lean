import Langlands.BaseChange.Unitary.SimilitudeFieldUnitMatching
import Langlands.BaseChange.Unitary.SimilitudeSplitRegularFundamentalLemmaProof
import Langlands.BaseChange.Unitary.SimilitudeRegularClasses
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription

/-! # The regular unit identity for unramified unitary similitude groups -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The regular unit identity for unramified unitary similitude groups in cyclic degree: the
regular stable matching holds for every unramified unitary similitude datum. The field case uses
the finite regular class representatives of the regular class description; the split case is the
unit part of the split regular fundamental lemma. -/
theorem unramifiedSimilitudeRegularUnitFundamentalLemma :
    UnramifiedSimilitudeRegularUnitFundamentalLemma.{u, v, z, w, a, b, r} (F := F) (n := n) := by
  intro D
  by_cases hC : IsField D.base.M
  · refine D.regularUnitMatching_of_field hC fun γ hγ => ?_
    have h := unramifiedSimilitudeRegularClassDescription D γ hγ
    exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact (unramifiedSimilitudeSplitRegularFundamentalLemma D
      ((D.isSplit_iff_not_isField).mpr hC)).2

end Langlands.BaseChange.Unitary
