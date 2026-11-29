import Langlands.Automorphic.Unramified.CyclicCuspidalFiberStatement
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement

/-! # Reduction of the weak base-change fibre trace equality to the cyclic cuspidal fibre -/

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

/-- The cyclic cuspidal fibre theorem gives equality of local traces on norm determinants
for any two cuspidal representations with a common weak base change. Both lower
presentations used to apply the fibre theorem have factor universe `uV`. -/
def WeakBaseChangeFiberNormTraceReductionStatement : Prop :=
  CyclicCuspidalFiberStatement.{uF, uE, uV, uV} →
    WeakBaseChangeFiberNormTraceStatement.{uF, uE, uV, uW}

end Langlands.Automorphic.Unramified
