import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs

/-! # Cocycle vanishing for quasi-split `E_8` on covers of degree two or three

Over a totally complex number field, a quasi-split simply connected absolutely almost-simple
group of type `E_8` has trivial cocycles on every finite Galois field cover of degree `2` or
`3`. This is the special case of `numberFieldTotallyComplexQuasiSplitTypeE8`, which gives
vanishing on every finite Galois field cover.
-/

universe u

namespace Langlands.GroupScheme

/-- Proof of `NumberFieldTotallyComplexTypeE8QuadraticCubicStatement`: specialize
`numberFieldTotallyComplexQuasiSplitTypeE8` to covers of degree `2` or `3`. -/
theorem numberFieldTotallyComplexTypeE8QuadraticCubic :
    NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} :=
  fun K _ _ _ G _ _ d e hsc habs hcart hqs L _ _ _ _ _ ξ =>
    numberFieldTotallyComplexQuasiSplitTypeE8 K G d e hsc habs hcart hqs L ξ

end Langlands.GroupScheme
