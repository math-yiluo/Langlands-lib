import Langlands.Geometry.Building.KPTorusRegressionStatement
import Langlands.Geometry.Building.KPNormOneKottwitzQuotient
import Langlands.Geometry.Building.KPUnramifiedNormOneQuotientCard

/-!
# Unramified norm-one tori: proof of `KPUnramifiedNormOneTorusStatement`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.Geometry.Building

/-- The norm-one torus `T = R¹_{E/F} 𝔾_m` of an unramified quadratic extension `E/F` inside
`SeparableClosure F`: for every KP building datum satisfying the one-group axioms,
`T(F)^0 = T(F)`, and at every facet the finite group of residue-field points of the reductive
quotient has `q + 1` elements. -/
theorem kpUnramifiedNormOneTorus : KPUnramifiedNormOneTorusStatement.{u} := by
  intro F _ _ _ _ E _ h2 hE D hD
  have hT0 := D.base.normOne_centralizerZero_map_eq_top_of_unramified h2 hE
  exact ⟨hT0, fun x => D.card_finiteReductiveQuotientGroup_of_unramifiedNormOne h2 hE hD hT0 x⟩

end Langlands.Geometry.Building
