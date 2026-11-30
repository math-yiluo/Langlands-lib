import Langlands.Geometry.Analytic.EtaleHomSheafProof
import Langlands.Geometry.Analytic.LocalizedEtaleSourceDescentReduction

/-! # Source descent of étaleness in the localized analytic category -/

universe u v w

namespace Langlands.Analytic.SaturatedAtlasPresentation

/-- Étaleness descends along a jointly surjective family of étale arrows to
the source over every complete ultrametric normed field. -/
theorem localizedEtaleSourceDescent : LocalizedEtaleSourceDescentStatement.{u, v, w} :=
  localizedEtaleSourceDescent_of_etaleHomSheaf etaleHomSheaf

end Langlands.Analytic.SaturatedAtlasPresentation
