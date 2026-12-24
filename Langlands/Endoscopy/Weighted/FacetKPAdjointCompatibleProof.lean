import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof

/-! # The Moy–Prasad Lie lattices of a valid assignment descend to the reduced building

This module proves `KPAdjointCompatibleStatement` (module `Langlands.Endoscopy.Weighted.FacetKP`):
for every datum of a Bruhat–Tits assignment and every proof `hP` of the apartment axioms, the
lattices `kpLieFiltration (𝔅.datum F G hG) hP` satisfy `IsAdjointCompatible`. It is the
general building result `Langlands.Geometry.Building.lieFiltrationData_isAdjointCompatible`
applied to the base of the datum; validity and unramified descent of the assignment are not used.
-/

noncomputable section

universe u

namespace Langlands.Endoscopy.Weighted.Facet

open Langlands.Geometry.Building

/-- **KP §13.3.4 for the data of an assignment.** The constructed Moy–Prasad Lie lattices of
every datum of a valid Bruhat–Tits assignment with unramified descent are compatible with the
reduced-building quotient. -/
theorem kpAdjointCompatible : KPAdjointCompatibleStatement.{u} := by
  intro 𝔅 _ _ F _ _ _ _ G _ hG hP
  exact lieFiltrationData_isAdjointCompatible (𝔅.datum F G hG).base hP

end Langlands.Endoscopy.Weighted.Facet
