import Langlands.Geometry.Building.DepthZero.GeneralLinearStatement
import Langlands.Geometry.Building.DepthZero.GeneralLinear.DepthZeroQuotient
import Langlands.Geometry.Building.DepthZero.GeneralLinear.VertexReductive

/-!
# Depth zero at the vertices of `GL_N`

Proof of `GeneralLinearVertexDepthZeroStatement`. Let `D` be building data of `GL_N` over a
nonarchimedean local field `F` satisfying the one-group axioms and `x` a vertex facet.

* The special fibre of the neutral model at `x` is connected reductive
  (`GeneralLinearParahoric.isConnectedReductive_neutral_specialFibre_of_vertex`, a Lie-dimension
  count).
* If `P_x = g K g⁻¹`, `K = GL_N(𝒪[F])`, then `P_{x,0+}` is normal in `P_x` and
  `P_x / P_{x,0+} ≃ GL_N(𝓀[F])` by the reduction of `g⁻¹ p g`
  (`GeneralLinearDepthZero.vertex_quotientEquiv`).
* Such a `g` exists (`generalLinearVertexParahoric`), so the finite reductive quotient has
  `|GL_N(𝓀[F])| = ∏_{i < N} (q^N - q^i)` elements
  (`GeneralLinearDepthZero.vertex_card_finiteReductiveQuotientGroup`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open BruhatTits.IntegralModels

/-- Proof of `GeneralLinearVertexDepthZeroStatement`: at a vertex facet of building data of
`GL_N`, the neutral special fibre is connected reductive, the finite reductive quotient is
`GL_N(𝓀[F])` in size, and `P_x / P_{x,0+} ≃ GL_N(𝓀[F])` through any conjugation
`P_x = g K g⁻¹` and reduction. -/
theorem generalLinearVertexDepthZero : GeneralLinearVertexDepthZeroStatement.{u} := by
  intro F _ _ _ _ N D hD K q x hx
  exact ⟨GeneralLinearParahoric.isConnectedReductive_neutral_specialFibre_of_vertex D hD x hx,
    GeneralLinearDepthZero.vertex_card_finiteReductiveQuotientGroup D hD x hx,
    fun g hg => GeneralLinearDepthZero.vertex_quotientEquiv D hD x g hg⟩

end Langlands.Geometry.Building
