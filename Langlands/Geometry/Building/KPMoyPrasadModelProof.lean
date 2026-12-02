import Langlands.Geometry.Building.KPMoyPrasadModelStatements
import Langlands.Geometry.Building.KPMoyPrasadModelDescent
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadDescent

/-! # Proof: the models `𝒢_{x,r}` over the integers of `F`

This module proves `MoyPrasadModelStatement` (KP §9.8.2 and Proposition 9.8.3(2) at the
constant concave function `r`; Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023)).
The model is the descended model of `exists_minimalCongruentMoyPrasadModel`; its points over
`𝒪[F]` are the `G(F)`-points of its points over the integers of `K`, which are `P_{x,r}` by
`comap_minimalCongruentMoyPrasad_eq`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- **KP §9.8.2 and Proposition 9.8.3(2) at constant depth.** The model `𝒢_{L.e x, r}` over the
integers of `K` descends to a smooth model over `𝒪[F]` with geometrically connected fibres, whose
`𝒪[F]`-points are `P_{x,r}`. -/
theorem moyPrasadModel : MoyPrasadModelStatement.{u} := by
  intro F _ _ _ _ G _ P hP h t L x r
  obtain ⟨M, hM, hconn, hpts⟩ := L.exists_minimalCongruentMoyPrasadModel x r
  refine ⟨M, hM, hconn, hpts, ?_⟩
  rw [M.integralPoints_eq_comap_baseChangeUnramified, hpts]
  exact L.comap_minimalCongruentMoyPrasad_eq hP h x r

end Langlands.Geometry.Building
