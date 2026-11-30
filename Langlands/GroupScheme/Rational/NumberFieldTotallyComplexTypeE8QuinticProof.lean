import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8TowerInputs

/-! # `H¹ = 1` on quintic Galois covers for quasi-split `E₈` over totally complex fields

Over a totally complex number field, every cocycle of a quasi-split simply connected
absolutely almost-simple group of type `E₈` on a Galois field cover of degree `5` is trivial
(`NumberFieldTotallyComplexTypeE8QuinticStatement`). This is the case `p = 5` of
Chernousov's Theorem 6.29 in Platonov–Rapinchuk, over a totally complex number field.

The theorem `numberFieldTotallyComplexTypeE8Quintic` specializes
`numberFieldTotallyComplexQuasiSplitTypeE8`, the vanishing on every finite Galois field
cover, to covers of degree `5`. -/

universe u

namespace Langlands.GroupScheme

/-- **`H¹ = 1` on Galois covers of degree `5` for quasi-split simply connected `E₈` over
totally complex number fields.** Every cocycle of such a group on a Galois field cover of
degree `5` is trivial. The degree hypothesis is not used: the vanishing holds on every
finite Galois field cover by `numberFieldTotallyComplexQuasiSplitTypeE8`. -/
theorem numberFieldTotallyComplexTypeE8Quintic :
    NumberFieldTotallyComplexTypeE8QuinticStatement.{u} := by
  intro K _ _ _ G _ _ d e hsc habs hE8 hqs L _ _ _ _ _ ξ
  exact numberFieldTotallyComplexQuasiSplitTypeE8 K G d e hsc habs hE8 hqs L ξ

end Langlands.GroupScheme
