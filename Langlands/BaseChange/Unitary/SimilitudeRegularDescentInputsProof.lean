import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription
import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterionProof
import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishingProof
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm

/-! # Regular descent inputs for unramified unitary similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- All six local inputs to regular spherical descent hold for any coefficient algebra. -/
theorem similitudeRegularDescentInputs {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) :
    SimilitudeRegularDescentInputs D :=
  ⟨unramifiedSimilitudeRegularClassDescription D, unramifiedSimilitudeEllipticNormCriterion D,
    unramifiedSimilitudeRegularNonNormVanishing D, unramifiedSimilitudeConstantTermDescent D,
    unramifiedSimilitudeTwistedConstantTermDescent D, unramifiedSimilitudeNormPairConstantTerm D⟩

end Langlands.BaseChange.Unitary
