import Langlands.Global.RankinSelberg.ComplexPlaceContragredientReduction
import Langlands.Global.RankinSelberg.ComplexPlaceParameterIrreducibleProof
import Langlands.Global.RankinSelberg.ComplexStandardPairingParameterProof

/-! # The complex-place parameter of a contragredient cuspidal realization -/

universe u

namespace Langlands.Global.RankinSelbergGlobal

/-- If `Td` is contragredient to the actual cuspidal realization `T`, and `d`, `dd` are
parameters of `T`, `Td` at the complex place `w`, then `dd` is a permutation of the list of
inverse characters of `d`. -/
theorem complexPlaceContragredientParameter :
    ComplexPlaceContragredientParameterStatement.{u} :=
  complexPlaceContragredientParameterReduction.{u} complexPlaceParameterIrreducible.{u}
    complexStandardPairingParameter

end Langlands.Global.RankinSelbergGlobal
