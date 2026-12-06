import Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassPlaceLevelReduction
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof

/-!
# Finiteness of the Hecke class relative to a division-algebra summand

The uniform levels at the places of `Ω` supply the premise of the place-level
reduction of the relative finiteness theorem.
-/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- In the given Hilbert sum family, the indices of the summands in the
Hecke class of `T₀` form a finite set. -/
theorem divisionAlgebraRelativeHeckeClassFiniteness :
    DivisionAlgebraRelativeHeckeClassFinitenessStatement :=
  divisionAlgebraRelativeHeckeClassPlaceLevelReduction divisionOutsideComponentsPlaceLevel

end Langlands.Automorphic.DivisionHeckeClass
