import Langlands.Geometry.Building.KPMoyPrasadLieLatticeStatements

/-! # Independence of the lattices `𝔤_{x,r}` from the chosen model: proof

This module proves `MoyPrasadLieIndependenceStatement` (KP Corollary 2.10.11 for the lattices
`𝔤_{x,r} = Lie(𝒢_{x,r})`): a smooth model of `G` over `𝒪[F]` with the integral points of the
chosen model `𝒢_{x,r}` over the integers of the maximal unramified extension has Lie lattice
`𝔤_{x,r}`.
-/

universe u

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

/-- **KP Corollary 2.10.11 for the lattices `𝔤_{x,r}`.** Every smooth model `M` of `G` over
`𝒪[F]` whose integral points over the integers of the maximal unramified extension are those of
the chosen model `𝒢_{x,r}` has Lie lattice `𝔤_{x,r} = Lie(𝒢_{x,r})`. -/
theorem moyPrasadLieIndependence : MoyPrasadLieIndependenceStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x r M hM hpts
  exact IntegralModel.lieLattice_eq_of_unramified hM (P.moyPrasadModel_isSmooth hG hP h x r) hpts

end Langlands.Geometry.Building
