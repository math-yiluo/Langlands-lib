import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof

/-!
# Density of the source-regular matching rows

This file proves `StrongDensityStatement`, a density input for the injectivity of transfer
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
Proposition I.4.11(i): for norm data `N` and an auxiliary space `E`, the matching rows
`N.rows E` are dense in the strongly regular rational points of the auxiliary group. The
proof applies `NormDensityStatement.strong` to `normDensity`.
-/

universe u

namespace Langlands.Endoscopy.SimultaneousTransfer

/-- The source-regular matching rows of an auxiliary space are dense. -/
theorem strongDensity : StrongDensityStatement.{u} :=
  normDensity.strong

end Langlands.Endoscopy.SimultaneousTransfer
