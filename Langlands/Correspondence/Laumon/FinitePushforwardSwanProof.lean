import Langlands.Correspondence.Laumon.FinitePushforwardSwanReduction
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.FinitePushforwardMonodromyProof
import Langlands.Correspondence.Laumon.InducedCompletionSwanProof

/-!
# Swan conductors under a finite direct image of curves

For a finite morphism `f : Y → X` of smooth integral curves over a finite field with separable
extension of function fields, a constructible `ℓ`-adic complex `K` on `Y` and a closed point
`x` of `X`,

`deg x · s_x(f_! K) = Σ_{y ↦ x} deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))`.

The reduction `finitePushforwardSwan_of_inputs` derives this from the local-terms theorem, the
induced generic monodromy of `f_! K`, and the Swan comparison for induced representations at a
closed point.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The Swan clause of the conductor formula for a finite direct image of curves: the
degree-weighted signed Swan term of `f_! K` at `x` is the sum, over the closed points `y` above
`x`, of the degree-weighted Swan terms of `K` corrected by `(δ_y + 1 − e_y)` times the generic
rank. -/
theorem finitePushforwardSwan : FinitePushforwardSwanStatement.{u} :=
  finitePushforwardSwan_of_inputs localTermsStatement finitePushforwardGenericMonodromy
    inducedCompletionSwan

end Langlands.Henniart.Laumon
