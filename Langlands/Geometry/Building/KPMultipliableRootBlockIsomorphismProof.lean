import Langlands.Geometry.Building.MultipliableRootAdaptedChart
import Langlands.Geometry.Building.KPUnramifiedRootFiberOneStabilizerProof

/-! # The Moy–Prasad isomorphism for root blocks of multipliable relative roots: proof

This module proves `MultipliableRootBlockIsomorphismStatement`: the root-block component of
KP Theorem 13.5.1 (1) for a multipliable relative root. The argument is
`multipliableRootBlockIsomorphism_of_oneStabilizer` (module `MultipliableRootAdaptedChart`),
applied to the depth-zero fixer of a lifted apartment point in a relative root group over the
maximal unramified extension, `unramifiedRootFiberOneStabilizer` (module
`KPUnramifiedRootFiberOneStabilizerProof`).
-/

universe u

namespace Langlands.Geometry.Building

/-- **The Moy–Prasad isomorphism for the root block of a multipliable relative root.** Let `P`
satisfy the apartment axioms, `x` be a point of its apartment, and `a` a relative root that is
not twice a relative root, with `2a` a relative root. For `0 < r ≤ s ≤ 2r`,
`U_{a,x,r}U_{2a,x,r} / U_{a,x,s}U_{2a,x,s} ≅ (u_{a,x,r} + u_{2a,x,r}) / (u_{a,x,s} + u_{2a,x,s})`
as abstract groups, for the lattices of the `LieFiltrationData` built from the models chosen from
`hZ`, `hU` and `hOrder` (KP Theorem 13.5.1 (1), root-block component). -/
theorem multipliableRootBlockIsomorphism : MultipliableRootBlockIsomorphismStatement.{u} :=
  multipliableRootBlockIsomorphism_of_oneStabilizer unramifiedRootFiberOneStabilizer

end Langlands.Geometry.Building
