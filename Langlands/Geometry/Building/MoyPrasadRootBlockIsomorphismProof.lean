import Langlands.Geometry.Building.RootModelUnramifiedLattice
import Langlands.Geometry.Building.KPUnramifiedRootFiberOneStabilizerProof
import Langlands.Geometry.Building.KPMultipliableRootBlockIsomorphismProof

/-! # The Moy–Prasad isomorphism for root blocks

This module proves `MoyPrasadRootBlockIsomorphismStatement`, the root-block component of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1 (1), by a case
distinction on whether twice the root is a relative root. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- **The Moy–Prasad isomorphism for root blocks**, from its multipliable case and the
description of the depth-zero fixer of a lifted apartment point in `U_a(K)`: for `2a` not a
root the isomorphism is `rootBlock_hasMoyPrasadQuotientIso_of_double_not_mem`, and for `2a` a
root the hypothesis of the statement gives `s ≤ 2r`. -/
theorem moyPrasadRootBlockIsomorphism_of_multipliable
    (hfix : UnramifiedRootFiberOneStabilizerStatement.{u})
    (hmult : MultipliableRootBlockIsomorphismStatement.{u}) :
    MoyPrasadRootBlockIsomorphismStatement.{u} := by
  intro F _ _ _ _ G _ P hZ hU hOrder hP x α hndiv r s hr hrs hcase
  by_cases h2a : 2 • α.1 ∈ relativeRoots P.i
  · exact hmult F G P hZ hU hOrder hP x α hndiv h2a r s hr hrs
      (hcase.resolve_left (not_not.mpr h2a))
  · exact P.rootBlock_hasMoyPrasadQuotientIso_of_double_not_mem hU hP hfix hZ hOrder x α h2a r s

/-- **The Moy–Prasad isomorphism for root blocks (KP Theorem 13.5.1 (1), root-block
component).** Let `a` be a relative root of `P` that is not twice a relative root, and
`0 < r ≤ s`, with `2a` not a relative root or `s ≤ 2r`. Then
`U_{a,x,r}U_{2a,x,r} / U_{a,x,s}U_{2a,x,s} ≅ (u_{a,x,r} + u_{2a,x,r}) / (u_{a,x,s} + u_{2a,x,s})`
for the Lie lattices of the `LieFiltrationData` built from the models chosen from `hZ`, `hU` and
`hOrder`. -/
theorem moyPrasadRootBlockIsomorphism : MoyPrasadRootBlockIsomorphismStatement.{u} :=
  moyPrasadRootBlockIsomorphism_of_multipliable unramifiedRootFiberOneStabilizer
    multipliableRootBlockIsomorphism

end Langlands.Geometry.Building
