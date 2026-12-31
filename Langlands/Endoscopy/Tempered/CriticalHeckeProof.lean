import Langlands.Endoscopy.Tempered.CriticalHeckeStatement
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Stabilization.Global.BlockEvaluationProof
import Langlands.Stabilization.Global.CompatibleFamilyProof
import Langlands.Stabilization.Global.CuspidalSectionsProof
import Langlands.Stabilization.Global.HeckeComparisonRowsProof
import Langlands.Stabilization.Global.HeckeDiscreteTensorProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.HeckeFamilyProof
import Langlands.Stabilization.Global.HeckeIndividualFactorsProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeLocalFactorsProof
import Langlands.Stabilization.Global.HeckeLocalProof
import Langlands.Stabilization.Global.HeckeLocalRowsProof
import Langlands.Stabilization.Global.HeckeLocalizationProof
import Langlands.Stabilization.Global.HeckeMultiplicityProof
import Langlands.Stabilization.Global.HeckeOutsideHaarProof
import Langlands.Stabilization.Global.HeckeOutsideVectorsProof
import Langlands.Stabilization.Global.HeckePositiveProof
import Langlands.Stabilization.Global.HeckeProductBoundsProof
import Langlands.Stabilization.Global.HeckeProductRowsProof
import Langlands.Stabilization.Global.HeckePureTensorsProof
import Langlands.Stabilization.Global.HeckeRamifiedProof
import Langlands.Stabilization.Global.HeckeSelectedFactorsProof
import Langlands.Stabilization.Global.HeckeSphericalCopyProof
import Langlands.Stabilization.Global.HeckeSphericalTensorProof
import Langlands.Stabilization.Global.HeckeSupplementaryProof
import Langlands.Stabilization.Global.HeckeTensorProof
import Langlands.Stabilization.Global.HeckeUniformSphericalProof
import Langlands.Stabilization.Global.HeckeWeightsProof
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Stabilization.Global.LiftedAverageProof
import Langlands.Stabilization.Global.LiftedDescentProof
import Langlands.Stabilization.Global.LocalCuspidalProof
import Langlands.Stabilization.Global.LocalTraceInterpolationProof
import Langlands.Stabilization.Global.OrbitProductsProof
import Langlands.Stabilization.Global.OrbitSumsProof
import Langlands.Stabilization.Global.OrbitalProductsProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.StandardFourierProof
import Langlands.Stabilization.Global.StandardRowsProof
import Langlands.Stabilization.Global.StandardTraceInterpolationProof
import Langlands.Stabilization.Global.StandardTransitionProof
import Langlands.Stabilization.Global.SupplementaryProductsProof
import Langlands.Stabilization.Global.SupplementarySectionsProof
import Langlands.Stabilization.Global.SupplementaryTracesProof
import Langlands.Stabilization.Spectral.FiniteRankSeparationProof
import Langlands.Stabilization.StandardModel.CompanionTraceProof
import Langlands.Stabilization.StandardModel.FamilyCompanionProof
import Langlands.Stabilization.StandardModel.FamilyCompanionTensorProof
import Langlands.Stabilization.StandardModel.FamilyTracesProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupTraceProof

/-! # Assembly of the Hecke lemmas for the critical families -/

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Global
open Langlands.Analysis.OperatorIdeals Langlands.Stabilization.Spectral
open Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe B V₁ Z T Q y d₁ a₁ b₂ c₁ y₁ n₁ g₁

set_option maxHeartbeats 3000000

theorem criticalHecke : CriticalHeckeStatement.{B,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁} :=
  ⟨{ family := heckeFamily
     levels := heckeLevels
     projection := familyProjection
     weights := heckeWeights
     multiplicity := heckeMultiplicity
     traces := familyTraces
     companion := familyCompanion
     negative := companionTrace
     hilbert := hilbertSumTrace
     hecke := heckeSupplementary
     localize :=
     { comparison := heckeComparisonRows
       rows :=
       { blocks := blockEvaluation
         products := orbitalProducts
         joint := jointTensor
         assembly := heckeFamilyProduct
         tests := placeTests
         ramified := heckeRamified
         tensor := heckeTensor
         globalBasis := operatorTraceBasis
         localBasis := operatorTraceBasis
         linear := operatorTraceLinearity
         transition := standardTransition
         rows := standardRows
         fourier := standardFourier
         trace := trace_expansion
         sections := cuspidalSections }
       outside := heckeOutsideVectors
       localization := heckeLocalization
       regular :=
       { bounds := heckeProductBounds
         cuspidal := localCuspidal
         linear := operatorTraceLinearity
         rows := heckeLocalRows
         orbits := orbitProducts
         standard := standardTraceInterpolation
         separation := finiteRankSeparation
         interpolation := localTraceInterpolation }
       descent := liftedDescent
       average := liftedAverage
       levi := liftedAverage
       standard := liftedAverage
       ideal := traceClassIdeal
       idealRow := traceClassIdeal
       linear := operatorTraceLinearity
       cyclic := operatorTraceCyclicity
       cyclicRow := operatorTraceCyclicity }
     products := supplementaryProducts
     supplementary :=
     { place := placeTests
       family := heckeFamilyProduct
       single := heckeLocal
       rows := heckeProductRows
       positive := heckePositive
       leading := leadingOrbitSums
       sections := supplementarySections
       orbits := orbitProducts
       traces := supplementaryTraces
       standard := standardTraceInterpolation
       separation := finiteRankSeparation
       interpolation := localTraceInterpolation } },
   { select := heckeSelectedFactors
     factors :=
     { localFactors := heckeLocalFactors
       individual := heckeIndividualFactors
       discrete := heckeDiscreteTensor
       haar := heckeOutsideHaar
       spherical := heckeSphericalTensor
       pure := heckePureTensors
       copy := heckeSphericalCopy }
     discrete := heckeDiscreteTensor
     uniform := heckeUniformSpherical
     companion := familyCompanionTensor }⟩

end Langlands.Endoscopy.Tempered
