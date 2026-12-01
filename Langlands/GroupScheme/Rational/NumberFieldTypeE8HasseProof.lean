import Langlands.GroupScheme.Rational.NumberFieldTypeE8HasseReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE8QuadraticSplittingHasseProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE8TotallyComplexProof

/-! # The Hasse kernel in type `E₈` over number fields -/

universe u

namespace Langlands.GroupScheme

/-- For a simply connected absolutely almost-simple group of type `E₈` over a
number field, a cocycle on a finite Galois field cover is trivial if its pullback
to the full cover is trivial at every place. -/
theorem numberFieldTypeE8Hasse : NumberFieldTypeE8HasseStatement.{u} :=
  numberFieldTypeE8Hasse_of_totallyComplex_of_quadraticSplitting
    numberFieldTotallyComplexTypeE8 numberFieldTypeE8QuadraticSplittingHasse

end Langlands.GroupScheme
