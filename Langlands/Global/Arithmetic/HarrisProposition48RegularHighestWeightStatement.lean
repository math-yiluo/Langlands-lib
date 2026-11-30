import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerParameterData
import Langlands.Global.Arithmetic.HarrisProposition48SpacedData
import Langlands.Automorphic.RegularHighestWeight

/-!
# Regular highest weight from the induced complex-place parameters

A statement only, for the induction of Harris (1998), Proposition 4.8, in the
form where the theorem of Clozel and Kottwitz is applied with regular highest
weight (Henniart 2001, §5.5). It is the counterpart, for weights at distance at
least `2`, of `Proposition48InducedParameterRegularAlgebraicStatement`: if `ξ`
is algebraic after the twist of parity `[E' : E] - 1`, has weights at distance at
least `2` above every place of `E` and is conjugate inverse, then every cuspidal
class over `E` with the complex-place parameters of the representation induced
from `ξ` has regular highest weight.

Nothing is proved here.
-/

noncomputable section

universe uF

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic

/-- Regular highest weight from the induced parameters. If `ξ` is algebraic
after the twist of parity `[E' : E] - 1`, has weights at distance at least `2`
above every place of `E` (`IsRelativelySpaced`) and is conjugate inverse, then
every cuspidal class over `E` with the complex-place parameters of the
representation induced from `ξ` has regular highest weight. -/
def Proposition48InducedParameterRegularHighestWeightStatement : Prop :=
  ∀ (Q : Proposition48Problem.{uF}),
    IsAlgebraicAfterTwist (Module.finrank Q.E Q.E' - 1) Q.ξ →
    IsRelativelySpaced Q.E Q.ξ → IsConjugateInverse Q.ξ →
    ∀ (r : ℕ) (c : CuspidalOperatorRealization.IsoClass Q.E r),
      Q.HasInducedComplexPlaceParameters c → c.HasRegularHighestWeight

end Langlands.Global.Harris
