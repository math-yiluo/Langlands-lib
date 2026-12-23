import Langlands.Global.TorusInfiniteDensityReduction
import Langlands.GroupScheme.Torus.AffineWeilRestrictionTorus

/-! # Density of rational points of a torus at the archimedean places -/

namespace Langlands.Global

open Langlands.GroupScheme

/-- For an affine torus `T` over a number field `F`, the rational points `T(F)` are dense in
the archimedean points `T(F ⊗ ℝ)`. -/
theorem torusInfiniteDensity : TorusInfiniteDensityStatement :=
  torusInfiniteDensity_of_weilRestriction fun F _ _ T _ _ hT =>
    AffineWeil.isTorus_restriction ℚ F T hT

end Langlands.Global
