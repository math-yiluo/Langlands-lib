import Langlands.Correspondence.Laumon.FiniteVanishingStalkRamification
import Langlands.Correspondence.Laumon.VanishingCyclesMapsProof

/-!
# Finite-level stalks of the nearby and vanishing cycles of strict charts

`finiteNearbyVanishingStalkAction` proves `FiniteNearbyVanishingStalkActionStatement`
(SGA 7 XIII, 1.3.2 and 2.1.1; SGA 4½, Th. finitude 3.2) for a finite field `k` and a chart
over `endRing k` that is locally of finite type and quasi-compact. It applies the reduction
`finiteNearbyVanishingStalkActionFromMaps` to the maps on the vanishing cycles supplied by
`vanishingCyclesMaps`, a proof of `VanishingCyclesMapsStatement`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Finite-level nearby and vanishing stalks of strict charts** (SGA 7 XIII, 1.3.2 and 2.1.1;
SGA 4½, Th. finitude 3.2). For a finite field `k`, a locally finite-type, quasi-compact chart
over `endRing k`, a finite discrete commutative coefficient ring in which the characteristic of
`k` is invertible, a bounded constructible input, a lifted rational point and a degree, the
nearby stalk cohomology is finite with continuous Galois action, and a compatible system of maps
on the vanishing cycles gives the same finiteness and continuity. -/
theorem finiteNearbyVanishingStalkAction : FiniteNearbyVanishingStalkActionStatement.{u} :=
  finiteNearbyVanishingStalkActionFromMaps.{u} vanishingCyclesMaps.{u}

end Langlands.Henniart.Laumon
