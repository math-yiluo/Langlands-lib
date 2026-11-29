import Langlands.Geometry.Building.KPTorusRegressionStatement
import Langlands.Geometry.Building.KPNormOneKottwitzQuotient
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneAnisotropyProof
import Langlands.GroupScheme.Rational.AnisotropicCentralizerNormKernel

/-!
# Ramified norm-one tori: proof of `KPRamifiedNormOneTorusStatement`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.Geometry.Building

/-- The norm-one torus `T = R¹_{E/F} 𝔾_m` of a ramified quadratic extension `E/F` inside
`SeparableClosure F`, in every residue characteristic: `T(F)^1 = T(F)`, and for every KP
building datum satisfying the one-group axioms `T(F)^0` has index `2` in `T(F)`. -/
theorem kpRamifiedNormOneTorus : KPRamifiedNormOneTorusStatement.{u} := by
  intro F _ _ _ _ E _ hdeg hram D _
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have hT : IsTorus (WeilGm.normOne (CommRingCat.of F) E) :=
    WeilGm.normOne_isTorus_of_finite_separable F E
  exact ⟨(WeilGm.normOneAnisotropy F E ‹_›).rationalCommonNormKernel_eq_top
      hT.isConnectedReductive_of_fieldSplitting,
    D.base.normOne_centralizerZero_map_index_of_not_unramified hdeg hram⟩

end Langlands.Geometry.Building
