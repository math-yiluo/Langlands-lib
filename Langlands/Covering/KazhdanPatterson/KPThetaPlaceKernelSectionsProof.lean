import Langlands.Covering.KazhdanPatterson.KPThetaPlaceKernelSectionsOfKFinite
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof

/-! # Vanishing of the exceptional residue after a local kernel substitution -/

namespace Langlands.KazhdanPatterson

universe u

/-- The residue of the rational torus sum vanishes after replacing a good local factor
by a vector killed by the local long intertwining integral. -/
theorem kpThetaPlaceKernelSections : KPThetaPlaceKernelSectionsStatement.{u} :=
  kpThetaPlaceKernelSections_of_kFinite kpExceptionalGlobalKernelKFinite

end Langlands.KazhdanPatterson
