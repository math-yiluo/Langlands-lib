import Langlands.Geometry.Building.TameDescent.MoyPrasadDescentReduction
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescentProof

/-!
# Tamely ramified descent of Moy–Prasad groups

`moyPrasadTameDescent` proves `MoyPrasadTameDescentStatement` (KP Proposition 12.9.4) by
applying the reduction `moyPrasadTameDescentReduction` (Proposition 12.9.4 follows from
Proposition 12.8.5 applied to `R_{L/K}(G_L)` with the action of `Gal(L/K)`) to the proof
`fixedPointMoyPrasad` of `FixedPointMoyPrasadStatement` (KP Proposition 12.8.5).
-/

universe u

namespace Langlands.Geometry.Building

/-- **KP Proposition 12.9.4.** Moy–Prasad groups and their smooth models descend along a
finite tamely ramified extension of `F^ur`. -/
theorem moyPrasadTameDescent : MoyPrasadTameDescentStatement.{u} :=
  moyPrasadTameDescentReduction fixedPointMoyPrasad.{u}

end Langlands.Geometry.Building
