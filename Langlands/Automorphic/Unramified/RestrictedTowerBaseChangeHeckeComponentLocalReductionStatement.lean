import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsStatement
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement

/-! # The tower comparison from the adjacent-step comparison -/

set_option autoImplicit false

universe uF uK uV uW

namespace Langlands.Automorphic.Unramified

/-- Equality propagation in one cyclic step suffices for the comparison of
the cuspidal bottom components at the two Hecke-family endpoints. -/
def RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement : Prop :=
  IsobaricWeakBaseChangeLocalConstituentsStatement.{uK, uK, uV, uW} →
    RestrictedTowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}

end Langlands.Automorphic.Unramified
