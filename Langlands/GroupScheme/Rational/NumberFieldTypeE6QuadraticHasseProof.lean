import Langlands.GroupScheme.Rational.NumberFieldTypeE6DistinguishedVerticesProof
import Langlands.GroupScheme.Rational.NumberFieldQuadraticOppositeMinimalParabolicLeviProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductProof
import Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseProof

/-! # The Hasse kernel of simply connected groups of type `E₆` on totally complex quadratic covers

Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 382–385:
for a simply connected absolutely almost-simple group of type `E₆` over a number field `F` and
a quadratic Galois extension `E/F` with `E` totally complex, every cocycle on `E/F` that is
locally trivial at every place is trivial.

The theorem `numberFieldTypeE6QuadraticHasse` proves `NumberFieldTypeE6QuadraticHasseStatement`
in every universe by applying `numberFieldTypeE6QuadraticHasse_of_minimalParabolicLevi` to the
proofs of its three inputs. The third input, `NumberFieldTypeE6QuadraticLeviHasseStatement`,
is obtained from `numberFieldTypeE6QuadraticLeviHasse_of_centralProduct` applied to
`numberFieldTypeE6QuadraticLeviCentralProduct` and `numberFieldOuterTypeAHasse`.
-/

universe u

namespace Langlands.GroupScheme

/-- Platonov–Rapinchuk §6.8, printed pp. 382–385: for a simply connected absolutely
almost-simple group of type `E₆` over a number field `F` and a quadratic Galois extension
`E/F` with `E` totally complex, every cocycle of `G` on `Spec E → Spec F` that is locally
trivial at every place of `F` is trivial. -/
theorem numberFieldTypeE6QuadraticHasse : NumberFieldTypeE6QuadraticHasseStatement.{u} :=
  numberFieldTypeE6QuadraticHasse_of_minimalParabolicLevi
    numberFieldTotallyComplexTypeE6DistinguishedVertices
    numberFieldQuadraticOppositeMinimalParabolicLevi
    (numberFieldTypeE6QuadraticLeviHasse_of_centralProduct
      numberFieldTypeE6QuadraticLeviCentralProduct numberFieldOuterTypeAHasse)

end Langlands.GroupScheme
