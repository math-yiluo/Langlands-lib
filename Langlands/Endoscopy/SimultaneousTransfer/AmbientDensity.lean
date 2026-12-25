import Langlands.Endoscopy.SimultaneousTransfer.Irrelevant
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof

/-!
# Density of the ambient matching rows on an auxiliary Levi

This file proves `AmbientDensityStatement`, the density input for vanishing on an
auxiliary Levi with empty rational matching sets in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.4.11, condition (3) and Proposition (i):
for norm data `N` and auxiliary Levi coordinates `W`, the ambient matching rows
`W.ambientRows N` are dense in the strongly regular rational points of the upstairs
Levi. The proof applies `NormDensityStatement.ambient` to `normDensity`.
-/

universe u

namespace Langlands.Endoscopy.SimultaneousTransfer

/-- The ambient matching rows on an auxiliary Levi are dense among its strongly
regular rational points. -/
theorem ambientDensity : AmbientDensityStatement.{u} :=
  normDensity.ambient

end Langlands.Endoscopy.SimultaneousTransfer
