import Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof
import Langlands.Correspondence.Laumon.StrictChartNearbyConstructibleProof

/-!
# Finiteness and continuity of the action on the finite nearby stalks

Bounded constructibility of the nearby cycles of strict charts supplies the premise of
`finiteNearbyStalkActionReduction`, yielding the finiteness of the stalk cohomology and the
continuity of its arithmetic Galois action.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- For a locally finite-type, quasi-compact chart over the end trait of a finite field,
the nearby stalk cohomology of a bounded constructible complex at a lifted rational point
is finite in every degree. Its arithmetic Galois action is continuous for the discrete
topology. The coefficient ring is finite, discrete and commutative, with the characteristic
of the base field invertible in it. -/
theorem finiteNearbyStalkAction : FiniteNearbyStalkActionStatement.{u} :=
  finiteNearbyStalkActionReduction strictChartNearbyConstructible

end Langlands.Henniart.Laumon
