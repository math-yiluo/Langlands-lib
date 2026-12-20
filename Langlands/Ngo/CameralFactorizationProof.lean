import Langlands.Ngo.CameralWallInverse
import Langlands.Ngo.CameralComparisonRegular
import Langlands.Ngo.CameralRootOpenProof
import Langlands.Ngo.CameralLanding
import Langlands.Ngo.KostantCentralizerComponentsProof

/-! # Factorization of the comparison through the root conditions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
universe u

namespace Langlands.Ngo

open Cameral

/-- Combine the component criterion for landing with extension of the inverse
over the root hyperplanes. -/
theorem cameralFactorization_of_components (hcomp : KostantCentralizerComponentsStatement.{u}) :
    CameralFactorizationStatement.{u} := by
  intro k _ G _ p hc b hb χ hχ ε hε j hj
  obtain ⟨I, hI, ⟨c⟩⟩ := p.isSplitTorus.exists_cocharacterCoordinates
  have := Module.Finite.equiv c.symm
  have := Module.Free.of_equiv c.symm
  have := Module.Finite.equiv p.rootDatum.toPerfPair.symm
  have := Module.Free.of_equiv p.rootDatum.toPerfPair.symm
  have := p.isReduced
  obtain ⟨e⟩ := toralCoverFree k _ _ _ p.rootDatum p.base hc
  have := Module.Free.of_basis e
  obtain ⟨N⟩ := cameralRootOpen k _ _ _ p.rootDatum p.base hc (fixedModel hc)
  have := N.affine
  have := N.smooth
  have := flat_regularCentralizer p hc b hb χ hχ ε hε
  have hi := (hj.unique_regularIso hc hb hχ hε).2
  have hm := hj.mem_rootPoints_of_components hcomp hc hb hχ hε
  have := Wall.inverse_of_landing hc hb hχ hε hj N.pointsIso hi hm
  exact ⟨asIso (factor j hm), factor_inclusion j hm⟩

/-- The normalized comparison identifies the regular centralizer with the
subgroup defined by the geometric root conditions. -/
theorem cameralFactorization : CameralFactorizationStatement.{u} :=
  cameralFactorization_of_components kostantCentralizerComponents

end Langlands.Ngo
