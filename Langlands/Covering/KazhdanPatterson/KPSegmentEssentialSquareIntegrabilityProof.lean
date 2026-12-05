import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPSegmentSquareIntegrabilityAssembly
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetProof

/-! # Essential square-integrability of segment heads -/

namespace Langlands.KazhdanPatterson

universe u

/-- Every head of a Kazhdan–Patterson segment with an irreducible quasicuspidal
base and a positive reducibility step is essentially square-integrable modulo
the actual centre (Kaplan–Lapid–Zou, Proposition 7.2). -/
theorem kpSegmentEssentialSquareIntegrability :
    KPSegmentEssentialSquareIntegrabilityStatement.{u} :=
  kpSegmentEssentialSquareIntegrability_of_formulas kpCasselmanSufficiency.{u, u}
    kpSegmentJacquet.{u} kpSegmentSocleHead.{u} kpMetaplecticTensorProduct.{u}

end Langlands.KazhdanPatterson
