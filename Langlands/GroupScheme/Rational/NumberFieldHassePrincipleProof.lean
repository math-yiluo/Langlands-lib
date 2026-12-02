import Langlands.GroupScheme.Rational.NumberFieldSimplyConnectedCenterModel
import Langlands.GroupScheme.Rational.NumberFieldAbsolutelyAlmostSimpleHasseKernelProof
import Langlands.LinearAlgebra.NumberFieldQuadraticIsometryProof

/-! # The Hasse principle for first cohomology over number fields

Milne, *Algebraic Groups* (2017), Theorem 25.64 (printed p. 562), over number fields: the map
`H¹(F, G) → ∏_v H¹(F_v, G)` is injective when `G` is semisimple and simply connected, when `G`
is semisimple with trivial centre, and when `G` is the orthogonal group of a nondegenerate
quadratic form. This module proves `NumberFieldHassePrincipleStatement` by applying the
reduction `numberFieldHassePrinciple_of_absolute` to the Hasse kernel for absolutely
almost-simple simply connected groups, `numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel`,
and to the Hasse–Minkowski isometry theorem, `Langlands.numberFieldQuadraticIsometry`. -/

universe u

namespace Langlands.GroupScheme

/-- Hasse principle for `H¹` over a number field (Milne 2017, Theorem 25.64, number-field
case): for a simply connected group, a semisimple group with trivial centre, or the isometry
group of a nondegenerate quadratic form, two cocycles on a finite separable field cover that
are cohomologous over every completion are cohomologous. -/
theorem numberFieldHassePrinciple : NumberFieldHassePrincipleStatement.{u} :=
  numberFieldHassePrinciple_of_absolute
    numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel
    Langlands.numberFieldQuadraticIsometry

end Langlands.GroupScheme
