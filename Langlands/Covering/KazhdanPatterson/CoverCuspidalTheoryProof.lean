import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryReduction
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof

/-! # The basic cuspidal theory of covered standard Levis of `GL_r` -/

namespace Langlands.KazhdanPatterson

universe u

/-- The embedding and finite-length assertions of Bernstein–Zelevinsky 2.5 and 2.8 and the
implications (iv) ⇒ (i) and (i) ⇒ (ii) of 2.9(a) for smooth complex representations inside
each covered standard Levi of `GL_r`. -/
theorem kpLeviCuspidalTheory : KPLeviCuspidalTheoryStatement.{u} :=
  kpLeviCuspidalTheory_of_inputs kpLeviParabolicGeometry kpLeviParabolicStages
    kpLeviCuspidalGeometricLemma kpLeviCuspidalSplitting

end Langlands.KazhdanPatterson
