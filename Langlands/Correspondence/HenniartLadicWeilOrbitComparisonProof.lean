import Langlands.Correspondence.HenniartLadicWeilOrbitEquiv
import Langlands.Correspondence.HenniartLadicWeilTransportProof

/-! # Unramified-twist orbit comparison of ℓ-adic Galois and complex Weil classes -/

namespace Langlands.Henniart

universe uK uΩ uW

/-- Transport of irreducible ℓ-adic Galois classes to the local Weil group induces an
equivalence of unramified-twist orbit spaces that sends the orbit of each class to the orbit
of its transport and carries every ℓ-adic refined stratum onto the complex Weil refined
stratum with the same rank, Swan exponent and torsion number, when `ℓ` differs from the
residue characteristic. -/
theorem ladicWeilOrbitComparison : LadicWeilOrbitComparisonStatement.{uK, uΩ, uW} :=
  ladicWeilOrbitComparison_of_transport ladicWeilTransport

end Langlands.Henniart
