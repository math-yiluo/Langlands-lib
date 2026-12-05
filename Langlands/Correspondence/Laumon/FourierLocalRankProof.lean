import Langlands.Correspondence.Laumon.AdicEulerPoincareReduction
import Langlands.Correspondence.Laumon.AffineLineEulerPoincareReduction
import Langlands.Correspondence.Laumon.CurveLocalizationEulerCharacteristicProof
import Langlands.Correspondence.Laumon.CyclicGaloisCoverCompactEulerTwistReduction
import Langlands.Correspondence.Laumon.CyclicGaloisCoverLisseTwistProof
import Langlands.Correspondence.Laumon.FiniteLocallyConstantGenericIsoProof
import Langlands.Correspondence.Laumon.FourierLocalRankEulerPoincareReduction
import Langlands.Correspondence.Laumon.GaloisCoverBoundaryModuleProof
import Langlands.Correspondence.Laumon.GaloisCoverInductionProof
import Langlands.Correspondence.Laumon.InfinitySheafSwanProof
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicReduction
import Langlands.Correspondence.Laumon.LatticeReductionModelReduction
import Langlands.Correspondence.Laumon.LatticeReductionRank
import Langlands.Correspondence.Laumon.LatticeReductionSwanProof
import Langlands.Correspondence.Laumon.LisseLatticeReductionProof
import Langlands.Correspondence.Laumon.LisseTorsionModelReduction
import Langlands.Correspondence.Laumon.MonodromyLatticeEulerCharacteristic
import Langlands.Correspondence.Laumon.OpenImmersionSheafSwan
import Langlands.Correspondence.Laumon.TorsionCompactCohomologyFiniteLowerStar
import Langlands.Correspondence.Laumon.TorsionCompletionSwanIndependenceProof
import Langlands.Correspondence.Laumon.TorsionGenericModuleFiniteLowerStarProof
import Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar
import Langlands.Correspondence.Laumon.TorsionInducedCompletionSwanProof
import Langlands.Correspondence.Laumon.TorsionOpenCurveRiemannHurwitzProof
import Langlands.Correspondence.Laumon.TorsionPrimeToCharGaloisCoverReduction
import Langlands.Correspondence.Laumon.ZeroExtensionLocalTermsProof

/-!
# Laumon's conductor formulas for the ranks of the Fourier transform

This file proves `FourierLocalRankStatement`, Laumon 1987, Proposition (2.3.1.1). The proof
assembles the Grothendieck–Ogg–Shafarevich formula on the affine line from its finite-coefficient
and ℓ-adic reductions and applies the rank reduction
`fourierLocalRank_of_affineLineEulerPoincare`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- Laumon's conductor formulas for the ranks of the arithmetic Fourier transform and their
inverse forms (Laumon 1987, Proposition (2.3.1.1)). -/
theorem fourierLocalRank : FourierLocalRankStatement.{u} := by
  have hLatticeEuler := latticeReductionEulerCharacteristicReduction
    finiteLocallyConstantGenericIso
    (latticeReductionModelReduction monodromyLatticeEulerCharacteristic.{u})
  have hPush := torsionFinitePushforwardStatement_of_inputs
    ⟨torsionCompactCohomologyFiniteLowerStar, torsionGenericRankFiniteLowerStar,
      torsionOpenCurveRiemannHurwitz,
      torsionPointSwanFiniteLowerStarReduction torsionGenericModuleFiniteLowerStar
        torsionInducedCompletionSwan⟩
  have hTwist :=
    cyclicGaloisCoverCompactEulerTwistReduction hLatticeEuler cyclicGaloisCoverLisseTwist
  have hCover := torsionPrimeToCharGaloisCoverReduction hPush galoisCoverInduction hTwist
    galoisCoverBoundaryModule
  have hTorsion := torsionEulerPoincareStatement_of_inputs torsionCompletionSwanIndependence
    (torsionEulerPoincareFormulaStatement_of_reductionInputs hPush galoisCoverInduction hCover)
  have hModel := lisseTorsionModelReduction
    lisseLatticeReduction latticeReductionRank latticeReductionSwan hLatticeEuler
  have hAdic := adicEulerPoincareReduction hTorsion localTermsStatement
    zeroExtensionLocalTerms hModel curveLocalizationEulerCharacteristic
  exact fourierLocalRank_of_affineLineEulerPoincare
    (affineLineEulerPoincareReduction hAdic localTermsStatement
      openImmersionSheafSwan infinitySheafSwan)

end Langlands.Henniart.Laumon
