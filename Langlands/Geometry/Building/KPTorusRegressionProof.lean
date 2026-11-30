import Langlands.Geometry.Building.KPTorusRegressionStatement
import Langlands.Geometry.Building.KPTorusBuildingProof
import Langlands.Geometry.Building.KPSplitTorusBuildingProof
import Langlands.Geometry.Building.KPAnisotropicTorusProof
import Langlands.Geometry.Building.KPUnramifiedNormOneTorusProof
import Langlands.Geometry.Building.KPRamifiedNormOneTorusProof

/-!
# Torus regression examples: proof of `KPTorusRegressionStatement`
-/

universe u

namespace Langlands.Geometry.Building

/-- The five torus regression examples for KP building data: every torus, split tori,
anisotropic tori, and the norm-one tori of unramified and of ramified quadratic extensions. -/
theorem kpTorusRegression : KPTorusRegressionStatement.{u} :=
  ⟨kpTorusBuilding, kpSplitTorusBuilding, kpAnisotropicTorus, kpUnramifiedNormOneTorus,
    kpRamifiedNormOneTorus⟩

end Langlands.Geometry.Building
