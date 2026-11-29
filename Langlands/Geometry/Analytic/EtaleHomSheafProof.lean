import Langlands.Geometry.Analytic.EtaleCoverHomDescentFinite
import Langlands.Geometry.Analytic.FiniteEtaleAffinoidHomDescent

/-! # Morphisms to an analytic space form an étale sheaf -/

universe u v

namespace Langlands.Analytic.SaturatedAtlasPresentation

/-- Morphisms to any localized analytic space satisfy étale descent over every
complete ultrametric normed field. -/
theorem etaleHomSheaf : EtaleHomSheafStatement.{u, v} :=
  etaleHomSheaf_of_finiteEtaleAffinoidHomDescent finiteEtaleAffinoidHomDescent

end Langlands.Analytic.SaturatedAtlasPresentation
