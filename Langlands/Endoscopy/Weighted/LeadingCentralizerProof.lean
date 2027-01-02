import Langlands.Endoscopy.Weighted.LeadingSquaresAssembly
import Langlands.Endoscopy.Weighted.FacetRechartProof
import Langlands.Endoscopy.Weighted.FacetMaxTorusReduction
import Langlands.Endoscopy.Weighted.FacetTameConjugacyProof
import Langlands.Endoscopy.Weighted.FacetNormalizerComparisonProof
import Langlands.Endoscopy.Weighted.FacetSpecialProof
import Langlands.Endoscopy.Weighted.LeadingSubsystemProof
import Langlands.Endoscopy.Weighted.LeadingDiscriminantProof
import Langlands.Endoscopy.Weighted.FacetSubsystemChartProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetTransporterMulProof
import Langlands.Endoscopy.Weighted.FacetTransporterRestrictProof
import Langlands.Endoscopy.Weighted.FacetMaxApartmentLeviProof
import Langlands.Endoscopy.Weighted.FacetSpecialCoveringProof

/-! # Compatible leading centralizers and orbit measures -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

theorem leadingCentralizer : LeadingCentralizerStatement.{i,x,y,r,u,u',w} :=
  leadingCentralizer_of_pieces facetRechart leadingSubsystem leadingSubsystem
    leadingDiscriminant leadingDiscriminant
    subsystemChart subsystemChart subsystemTransportStatement subsystemTransportStatement
    (facetMaxTorusOfComparison facetTameConjugacy facetTameConjugacy
      facetNormalizerComparison facetNormalizerComparison)
    facetSpecial pairedTransportersMul pairedTransportersRestrict
    maxApartmentLevi maxApartmentLevi specialCovering specialCovering

end Langlands.Endoscopy.Weighted.Facet
