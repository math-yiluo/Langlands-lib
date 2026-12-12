import Langlands.BaseChange.Unitary.SimilitudeHaarUnimodular
import Langlands.BaseChange.Unitary.SimilitudeModularCharacter

/-! # Proof that the unramified unitary similitude groups are unimodular -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

attribute [local instance high] SimilitudeModel.borelMeasurableSpace

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The volume-one Haar measures on the base and scalar-extended unitary similitude groups of
an unramified datum are right invariant. -/
theorem unramifiedSimilitudeHaarUnimodular (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeHaarUnimodular D := by
  obtain ⟨s, hs⟩ := D.exists_tendsto_base_scalar_pow
  obtain ⟨s', hs'⟩ := D.exists_tendsto_upper_scalar_pow
  exact ⟨D.base.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero hs,
    D.upper.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero hs'⟩

end Langlands.BaseChange.Unitary
