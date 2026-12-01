import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerReductionStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferNonContainedCase
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferContainedCase

/-!
# Proof of the reduction of the spaced monomial cyclic transfer

The cyclic transfer of monomial associations for characters with the spaced exact-stabilizer
datum of Proposition 4.8 follows from the one-place spaced Proposition 4.8, Arthur–Clozel
III.4.2(a) and the uniqueness of association, by cases on whether the image of the cyclic
field `E` in `L` lies in that of the inducing field `D`.
-/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

/-- The one-place spaced Proposition 4.8, Arthur–Clozel III.4.2(a) and the uniqueness of
association imply the spaced monomial cyclic transfer. -/
theorem henniartMonomialCyclicTransferExactStabilizerReduction :
    HenniartMonomialCyclicTransferExactStabilizerReductionStatement.{uK, uW, uP} := by
  intro hProp hLift hUnique c hc h F E D L Lg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ hprime ξ r π hreg hconj hπ p _ K K' e χ χs K₀ P Ps he hD
  by_cases hED : ∀ x : E, ∃ d : D, algebraMap D L d = algebraMap E L x
  · exact ClassFieldTheory.Global.RelativeWeilGroup.monomialCyclicTransfer_of_forall_mem_range
      c F E D L h hProp hc Lg hprime ξ π hreg hconj hπ K K' e χ χs K₀ P Ps he hD hED
  · exact ClassFieldTheory.Global.RelativeWeilGroup.monomialCyclicTransfer_of_not_forall_mem_range
      c F E D L h hLift hUnique hc hprime ξ π hreg hconj hπ hED

end Langlands.Global
