import Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticSplittingReduction
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof

/-! # Totally complex quadratic splitting fields in type `E_7`

Every simply connected absolutely almost-simple group of type `E_7` over a number field
becomes quasi-split over some totally complex quadratic extension
(`NumberFieldTypeE7QuadraticSplittingFieldStatement`). This is the type `E_7` case of
Platonov–Rapinchuk, Proposition 6.16, item (2), over number fields.

The theorem `numberFieldTypeE7QuadraticSplittingField` applies the reduction
`numberFieldTypeE7QuadraticSplittingReduction` to the vanishing of first cohomology of
quasi-split simply connected groups of type `E_7` over totally complex number fields,
`numberFieldTotallyComplexTypeE7`. -/

universe u

namespace Langlands.GroupScheme

/-- **Totally complex quadratic splitting fields in type `E_7`.** A simply connected
absolutely almost-simple group of type `E_7` over a number field `F` becomes quasi-split over
some totally complex quadratic extension of `F` inside the separable closure of `F`. -/
theorem numberFieldTypeE7QuadraticSplittingField :
    NumberFieldTypeE7QuadraticSplittingFieldStatement.{u} :=
  numberFieldTypeE7QuadraticSplittingReduction numberFieldTotallyComplexTypeE7

end Langlands.GroupScheme
