import Langlands.Correspondence.Laumon.TorsionPrimeToCharGaloisCoverReduction
import Langlands.Correspondence.Laumon.GaloisCoverInductionProof
import Langlands.Correspondence.Laumon.GaloisCoverBoundaryModuleProof
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardProof
import Langlands.Correspondence.Laumon.CyclicGaloisCoverCompactEulerTwistReduction
import Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwistProof
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.LatticeReductionModelReduction
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.MonodromyLatticeEulerCharacteristic

/-!
# The prime-to-ℓ Galois cover Euler characteristic formula

This module proves `TorsionPrimeToCharGaloisCoverStatement`, the finite-coefficient Euler
characteristic formula for sheaves trivialized by a Galois cover of order prime to `ℓ`. It adapts
to compact supports over a finite field the scalar formula that Raynaud obtains from Lemme 2
(Raynaud 1965, §4, p. 137). The proof applies
`torsionPrimeToCharGaloisCoverReduction` to the proved finite direct image, induction, cyclic twist
and boundary comparisons. The cyclic twist comparison comes from the monodromy lattice comparison
and lisse twist invariance.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The finite-coefficient Euler characteristic formula for sheaves trivialized by a Galois cover
of order prime to `ℓ`. -/
theorem torsionPrimeToCharGaloisCover : TorsionPrimeToCharGaloisCoverStatement.{u} := by
  have hEulerLattice : LatticeReductionEulerCharacteristicStatement.{u} :=
    latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso
      (latticeReductionModelReduction monodromyLatticeEulerCharacteristic)
  exact torsionPrimeToCharGaloisCoverReduction torsionFinitePushforward galoisCoverInduction
    (cyclicGaloisCoverCompactEulerTwistReduction hEulerLattice cyclicGaloisCoverLisseTwist)
    galoisCoverBoundaryModule

end Langlands.Henniart.Laumon
