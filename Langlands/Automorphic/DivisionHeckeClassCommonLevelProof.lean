import Langlands.Automorphic.DivisionHeckeClassCommonLevelReduction
import Langlands.Automorphic.DivisionHeckeClassPlaceLevelReduction
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof

/-!
# A common level for the Hecke class on a central division algebra

The place-level bound after Deligne–Kazhdan–Vignéras, B.1.d–e, gives a
single open subgroup of the finite adelic group for the Hecke class.
-/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- One open subgroup of the finite adelic group fixes a nonzero vector in
every irreducible closed invariant subspace in the Hecke class. -/
theorem divisionHeckeClassCommonLevel : DivisionHeckeClassCommonLevelStatement :=
  divisionHeckeClassCommonLevelReduction
    (divisionHeckeClassPlaceLevelReduction divisionOutsideComponentsPlaceLevel)

end Langlands.Automorphic.DivisionHeckeClass
