import Langlands.Endoscopy.Weighted.OrbitDeformationReduction
import Langlands.Endoscopy.Weighted.RootWeightProof
import Langlands.Endoscopy.Weighted.LeviWeightProof

/-! # The signed Levi deformation in polynomial orbit coordinates: proof -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m e

/-- Products of logarithms of the chart norms give radical terms, and the signed
Levi deformation agrees generically with a linear combination of such terms. -/
theorem orbitDeformation : OrbitDeformationStatement.{t,m,e} :=
  ⟨orbitProducts, orbitReduction_of ChamberWeight.rootHull ChamberWeight.leviWeight.2⟩

end Langlands.Endoscopy.Weighted.Unramified
