import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationProof
import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceCorrectionReduction
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceRelationsReduction

namespace Langlands.KazhdanPatterson

universe u

/-- The identity at an added place in Kazhdan and Patterson, *Corrections to Metaplectic
forms*, p. 419. -/
theorem kpThetaWhittakerPlaceCorrection : KPThetaWhittakerPlaceCorrectionStatement.{u} :=
  kpThetaWhittakerPlaceCorrectionStatement_of_relations kpLocalExceptionalSphericalWhittaker
    (kpThetaWhittakerPlaceRelationsStatement_of_sections
      kpPlaceSetWhittakerSeparation kpThetaPlaceKernelSections)

end Langlands.KazhdanPatterson
