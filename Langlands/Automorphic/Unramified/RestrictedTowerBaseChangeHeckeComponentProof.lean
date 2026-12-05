import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentLocalReduction
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsProof

/-! # Proof of the restricted tower comparison of Hecke components -/

noncomputable section

set_option autoImplicit false

universe uF uK uV uW

namespace Langlands.Automorphic.Unramified

/-- Restricted B6: the reduction of the tower comparison to the adjacent-step comparison,
applied to the proved adjacent-step comparison at the top field universe. -/
theorem restrictedTowerBaseChangeHeckeComponent :
    RestrictedTowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW} :=
  restrictedTowerBaseChangeHeckeComponentLocalReduction.{uF, uK, uV, uW}
    isobaricWeakBaseChangeLocalConstituents.{uK, uK, uV, uW}

end Langlands.Automorphic.Unramified
