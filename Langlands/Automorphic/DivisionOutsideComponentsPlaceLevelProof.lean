import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelReduction
import Langlands.Automorphic.DivisionMemberGammaExistsProof
import Langlands.Automorphic.DivisionMemberGammaLevelProof
import Langlands.Automorphic.DivisionOutsideComponentsGammaComparisonProof

/-!
# A uniform level at one place for the summands of `L²([G'])`

The corollary of Deligne–Kazhdan–Vignéras, B.1.e, follows from the existence,
local level bounds, and global comparison of the local gamma factors.
-/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- At each `v ∈ Ω`, a single open subgroup of `G'(E_v)` has a nonzero fixed
vector in every summand with the prescribed components. -/
theorem divisionOutsideComponentsPlaceLevel : DivisionOutsideComponentsPlaceLevelStatement :=
  divisionOutsideComponentsPlaceLevelReduction divisionMemberGammaExists
    divisionMemberGammaLevel divisionOutsideComponentsGammaComparison

end Langlands.Automorphic.DivisionHeckeClass
