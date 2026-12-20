import Langlands.Endoscopy.Weighted.UnitRealizationReduction
import Langlands.Endoscopy.Weighted.LocalDeformationReduction
import Langlands.Endoscopy.Weighted.LogChartsProof
import Langlands.Endoscopy.Weighted.BasisRestrictionProof
import Langlands.Endoscopy.Weighted.ParabolicFacesProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # Realization of ordinary unit germs from orbit charts and signed bases -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v r s e m

/-- Compact values, restricted avoidance, orbit charts and unit germs. -/
theorem unitRealization : UnitRealizationStatement.{u,v,r,s,e,m} :=
  unitRealization_of compactTermsReduction splitRadius logCharts.{0,0,r}.2.1
    BasisRestriction.signedBasis BasisRestriction.restriction orbitRow.{u,v,0,e}
    unitSpecialization.2.2.2

end Langlands.Endoscopy.Weighted.Unramified
