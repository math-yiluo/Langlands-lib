import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticHasseProof

/-! # The Hasse kernel of simply connected groups of type `E₆` over number fields

Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 382–385,
following Harder (1966): for a simply connected absolutely almost-simple group of type `E₆`
(inner or outer) over a number field, the localization map on Galois cohomology has trivial
kernel.

The theorem `numberFieldTypeE6Hasse` proves `NumberFieldTypeE6HasseStatement` in every
universe by applying `numberFieldTypeE6Hasse_of_totallyComplex_quadratic` to
`numberFieldTotallyComplexTypeE6Vanishing` (vanishing over totally complex number fields) and
`numberFieldTypeE6QuadraticHasse` (the Hasse principle on totally complex quadratic covers).
-/

universe u

namespace Langlands.GroupScheme

/-- Platonov–Rapinchuk §6.8, printed pp. 382–385: for a simply connected absolutely
almost-simple group `G` of type `E₆` over a number field `F` and a finite Galois extension
`L/F`, every cocycle of `G` on `Spec L → Spec F` that is locally trivial at every place of `F`
is trivial. -/
theorem numberFieldTypeE6Hasse : NumberFieldTypeE6HasseStatement.{u} :=
  numberFieldTypeE6Hasse_of_totallyComplex_quadratic
    numberFieldTotallyComplexTypeE6Vanishing numberFieldTypeE6QuadraticHasse

end Langlands.GroupScheme
