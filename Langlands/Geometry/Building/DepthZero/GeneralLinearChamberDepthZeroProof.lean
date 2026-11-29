import Langlands.Geometry.Building.DepthZero.GeneralLinearStatement
import Langlands.Geometry.Building.DepthZero.GeneralLinear.DepthZeroQuotient

/-!
# Depth zero at the chambers of `GL_N`

Proof of `GeneralLinearChamberDepthZeroStatement`. Let `D` be building data of `GL_N` over a
nonarchimedean local field `F` satisfying the one-group axioms and `C` a chamber.

* If `P_C = g I g⁻¹`, `I` the standard Iwahori subgroup, then `P_{C,0+} = g I⁺ g⁻¹` is normal in
  `P_C` and `P_C / P_{C,0+} ≃ (𝓀[F]ˣ)^N` by the residues of the diagonal entries of `g⁻¹ p g`
  (`GeneralLinearDepthZero.chamber_quotientEquiv`).
* Such a `g` exists (`generalLinearChamberParahoric`), so the finite reductive quotient has
  `(q - 1)^N` elements (`GeneralLinearDepthZero.chamber_card_finiteReductiveQuotientGroup`).
* For `N ≥ 2` the special fibre of the neutral model at `C` is not connected reductive
  (`GeneralLinearDepthZero.chamber_not_isConnectedReductive`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open BruhatTits.IntegralModels

/-- Proof of `GeneralLinearChamberDepthZeroStatement`: at a chamber of building data of `GL_N`,
the finite reductive quotient has `(q - 1)^N` elements, `P_C / P_{C,0+} ≃ (𝓀[F]ˣ)^N` through
any conjugation `P_C = g I g⁻¹` and the diagonal of the reduction, and for `N ≥ 2` the neutral
special fibre is not connected reductive. -/
theorem generalLinearChamberDepthZero : GeneralLinearChamberDepthZeroStatement.{u} := by
  intro F _ _ _ _ N D hD I q C hC
  exact ⟨GeneralLinearDepthZero.chamber_card_finiteReductiveQuotientGroup D hD C hC,
    fun g hg => GeneralLinearDepthZero.chamber_quotientEquiv D hD C hC g hg,
    fun hN => GeneralLinearDepthZero.chamber_not_isConnectedReductive D hD C hC hN⟩

end Langlands.Geometry.Building
