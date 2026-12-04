import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingProof
import Langlands.Geometry.Building.TameDescent.FixedPointApartmentDescent
import Langlands.Geometry.Building.TameDescent.ThetaUnramifiedDescentProof

/-! # The finite-group fixed-point theorem over a local field

`finiteGroupLocalBuilding` proves `FiniteGroupLocalBuildingStatement`. Let `𝔅` be a valid KP
building assignment satisfying unramified descent, `H` connected reductive over a nonarchimedean
local field `k`, and `Θ` a finite group of order prime to the residue characteristic acting on
`H`. Let `G` be connected reductive with an open immersion into a representative of `H^Θ`, such
that every split central torus of `G` over `k^ur` stays central in `H`. Then for every action of
`Θ` on `B(H)` by building isomorphisms along its automorphisms, there is an injective
`G(k)`-equivariant map `B(G) → B(H)` onto the `Θ`-fixed points, affine on apartments with linear
part the map on cocharacters (Prasad–Yu, Theorem 1.9 and §1.9.3).
-/

universe u

namespace Langlands.Geometry.Building

/-- Prasad–Yu, Theorem 1.9, over a nonarchimedean local field. The local reduction
`finiteGroupLocalBuildingReduction` combines the theorem over the maximal unramified extension
(`finiteGroupBuilding`), the extension of the finite-group action to the upper building
compatible with unramified descent (`thetaUnramifiedDescent`), and the descent of the apartment
formula to the local field (`fixedPointApartmentDescent`). -/
theorem finiteGroupLocalBuilding : FiniteGroupLocalBuildingStatement.{u} :=
  finiteGroupLocalBuildingReduction finiteGroupBuilding thetaUnramifiedDescent
    fixedPointApartmentDescent

end Langlands.Geometry.Building
