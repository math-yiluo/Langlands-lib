import Langlands.Shimura.Unitary.UnitaryRegularSphericalFundamentalLemmaOfUniform
import Langlands.Shimura.Unitary.UnitaryRegularFundamentalLemmaOfCoreProof
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof

/-!
# Spherical matching on unitary charts from the uniform relative theorem
-/

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange.Unitary

/-- Apply the chart theorem with the relative regular unit identity, then project
onto its assertion for arbitrary spherical tests. -/
theorem unitaryRegularSphericalFundamentalLemmaOfUniform :
    UnitaryRegularSphericalFundamentalLemmaOfUniform := fun h =>
  (unitaryRegularFundamentalLemmaOfCore h
    (fun _ _ _ _ _ _ _ _ => unramifiedSimilitudeRegularUnitFundamentalLemma)).1

end Langlands.Shimura.UnitaryFundamentalLemma
