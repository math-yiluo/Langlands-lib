import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof
import Langlands.Correspondence.Laumon.VanishingCyclesMapsProof

/-!
# The vanishing-cycles triangle and the system of maps on the chosen vanishing cycles

`vanishingCyclesTriangle` proves `VanishingCyclesTriangleStatement`: for every strict chart the
vanishing-cycles triangle `chartVanishingTriangle Λ f K` is distinguished with the exactness
of its long exact sequence of cohomology, and the chosen vanishing cycles carry a compatible
system of maps (`VanishingCyclesMaps.IsSystem`). It applies the reduction
`vanishingCyclesTriangleReduction` to the maps over `Ω_s` (`vanishingCyclesMaps`) and to the
comparison of the nearby cycles formed with `Ω_s` and with `Ω_a`
(`nearbyGenericFibreComparison_spec`).
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The vanishing-cycles triangle and its system of maps.** For every strict chart, the
vanishing-cycles triangle is distinguished and has its long exact sequence of cohomology, and
the chosen vanishing cycles carry maps with functoriality, the arithmetic action, and the
coefficient and generic-fibre comparisons (`VanishingCyclesMaps.IsSystem`). -/
theorem vanishingCyclesTriangle : VanishingCyclesTriangleStatement.{u} :=
  vanishingCyclesTriangleReduction vanishingCyclesMaps nearbyGenericFibreComparison_spec

end Langlands.Henniart.Laumon
