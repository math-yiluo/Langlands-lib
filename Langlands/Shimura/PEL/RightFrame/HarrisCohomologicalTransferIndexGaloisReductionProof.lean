import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisReductionProof
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferIndexGaloisReductionStatement

/-! # The cohomological-transfer reduction with the index tests -/

universe wS wR uV

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

/-- Every pointwise Galois statement already assumes the rank or signature alternative. -/
theorem harrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatum_iff_everyDatum :
    HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement.{uV} ↔
      HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV} := by
  constructor
  · intro h E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ _ hdiv hsig
    exact h D C hsig hdiv hsig
  · intro h E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ _ _ hdiv hsig
    exact h D C hdiv hsig

/-- The second index test supplies the averaged real test on the given signature range. -/
theorem harrisCohomologicalTransferIndexGaloisReduction :
    HarrisCohomologicalTransferIndexGaloisReductionStatement.{wS, wR, uV} := by
  intro hRepresentability htrace hpurity hisolation hIndex hmatching hbounded hnormalize
    E F A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r D L _ _ _ _ _ τ₀ C _ _ _ hdiv hsig
  refine harrisCohomologicalTransferGalois_of_representability D C hRepresentability
    htrace hpurity hisolation ?_ hmatching hbounded hnormalize hdiv hsig
  intro K _ _ j W _ _ _ ρ hsigReal hirr
  let : Algebra K ℂ := j.toAlgebra
  exact KottwitzReal.regularLefschetzRealInput_of_indexTests D C ρ (hIndex D C ρ)
    hirr (Nat.succ_pos r) hsigReal

/-- The index tests yield the cohomological-transfer Galois representation on every datum. -/
theorem harrisCohomologicalTransferGaloisReduction_of_indexTests
    (hRepresentability : DivisionCMRepresentabilityEveryDatumStatement)
    (htrace : CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR})
    (hpurity : CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR})
    (hisolation : CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement)
    (hIndex : HarrisKottwitzIndexRealTestsEveryDatumStatement)
    (hmatching : KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0})
    (hbounded : Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0})
    (hnormalize : Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0}) :
    HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV} :=
  harrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatum_iff_everyDatum.mp
    (harrisCohomologicalTransferIndexGaloisReduction hRepresentability htrace hpurity hisolation
      hIndex hmatching hbounded hnormalize)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
