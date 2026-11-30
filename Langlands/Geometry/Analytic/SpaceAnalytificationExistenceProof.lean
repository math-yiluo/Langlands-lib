import Langlands.Geometry.Analytic.AffineAnalytificationLocalizedEtaleProof
import Langlands.Geometry.Analytic.EtaleHomSheafProof
import Langlands.Geometry.Analytic.LocalizedEtalePullbackProof
import Langlands.Geometry.Analytic.LocalizedEtaleSourceDescent
import Langlands.Geometry.Analytic.SpaceAnalytificationChartQuotientProof
import Langlands.Geometry.Analytic.SpaceAnalytificationExistenceFiveInputReduction

/-! # Existence of analytifications of separated algebraic spaces -/

universe u

namespace Langlands.Analytic.SpaceAnalytification

open AffineAnalytification ExistenceReduction SaturatedAtlasPresentation

/-- A separated algebraic space locally of finite type has an analytification. -/
theorem spaceAnalytificationExistence : SpaceAnalytificationExistenceStatement.{u} :=
  spaceAnalytificationExistenceFiveInputReduction
    spaceAnalytificationChartQuotient.{u}
    etaleHomSheaf.{u, u}
    localizedEtaleSourceDescent.{u, u, u}
    affineAnalytificationLocalizedEtale.{u, u, u}
    (fun _ _ _ _ => localizedEtalePullbackBaseChange)

end Langlands.Analytic.SpaceAnalytification
