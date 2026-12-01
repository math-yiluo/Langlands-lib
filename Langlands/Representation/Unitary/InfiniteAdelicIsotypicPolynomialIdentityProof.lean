import Langlands.Representation.Unitary.InfiniteAdelicIsotypicPolynomialIdentityStatement
import Langlands.Global.InfiniteAdelicStarPolarRealization
import Langlands.Representation.Archimedean.StarPolarIsotypicIdentity

/-! # Proof of isotypic polynomial identities for `G(F_∞)` -/

noncomputable section

universe uF uE

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands

/-- **Isotypic polynomial identities for `G(F_∞)`.** The compact subgroup is the inverse image of
the unitary group under a star-closed polar matrix realization of `G(F_∞)`. -/
theorem infiniteAdelicIsotypicPolynomialIdentity :
    InfiniteAdelicIsotypicPolynomialIdentityStatement.{uF, uE} := by
  intro F _ _ G _ _ hG
  obtain ⟨J, _, _, ρ, hρ, hS⟩ := InfiniteAdelicGroupPoints.exists_starPolar_realization G hG
  obtain ⟨hK, h⟩ := Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_isStarPolar
    (G := InfiniteAdelicGroupPoints F G) ρ hρ hS
  exact ⟨Langlands.Archimedean.unitaryPreimage ρ, hK, fun ν _ => h ν⟩

end Langlands
