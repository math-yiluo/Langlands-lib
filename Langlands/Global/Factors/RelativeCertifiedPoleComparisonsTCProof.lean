import Langlands.Global.Factors.PoleComparisonTCStatement
import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsProof

/-!
# Certified pole comparisons over totally complex base fields

A proof of `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement`,
the totally complex form of Henniart (2000), Corollaire 2.4 and Lemme 2.8, in the witnessed
relative setting. It is the special case of the unrestricted
`relativeCertifiedPoleComparisons` for totally complex base fields.
-/

set_option autoImplicit false

universe uF uW uP

namespace Langlands.Global.PoleComparison

/-- **Henniart (2000), Corollaire 2.4 and Lemme 2.8, totally complex form**: over a totally
complex base field, the witnessed relative pairs admit certified pole comparisons at every
finite place and every nontrivial additive character. The unrestricted theorem
`relativeCertifiedPoleComparisons` applies; the instance `[NumberField.IsTotallyComplex F]`
is not used. -/
theorem relativeCertifiedPoleComparisonsTC :
    RelativeCertifiedPoleComparisonsTCStatement.{uF, uW, uP} := by
  intro F E _ _ _ _ _ _ _ _ c hc v ψ
  exact relativeCertifiedPoleComparisons.{uF, uW, uP} F E c hc v ψ

end Langlands.Global.PoleComparison
