import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetContinuationSeminormBound

/-!
# Proof of the entire continuation of the Jacquet integral of `GL_r(ℂ)`

Proof of `KPComplexJacquetEntireContinuationStatement`. See the paired Markdown.
-/

namespace Langlands.KazhdanPatterson

/-- **Entire continuation of the Jacquet integral of `GL_r(ℂ)`.** For every flat family of the
principal series of `GL_r(ℂ)`, the Jacquet integral on the dominant region is the restriction of an
entire function of the parameter. -/
theorem kpComplexJacquetEntireContinuation : KPComplexJacquetEntireContinuationStatement :=
  kpComplexJacquetEntireContinuation_of_seminormBound kpComplexJacquetContinuationSeminormBound

end Langlands.KazhdanPatterson
