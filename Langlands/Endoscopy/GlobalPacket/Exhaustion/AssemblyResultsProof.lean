import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicModelsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AdelicSlicesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AssemblyResults
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedSlicesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.CompactSlicesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.GlobalAssemblyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeEquivalenceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeKernelsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointMatchesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointSpanProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelSlicesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalActionProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssemblyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalRangeProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketActionProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketComparisonProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketProjectionProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketValuesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalMatchingProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalSystemProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductTraceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureFactorsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.RestrictedHilbertProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleAssemblyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleInputsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceActionProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAssemblyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceBoundsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFactorsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFamilyProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceL1Proof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceMatchesProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceOperatorsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceProductsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTraceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceTransferProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SmoothFactorsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SumEquivalenceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricAlgebraProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricKernelsProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceEquivalenceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.TraceMatchProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.UniformRangeProof
import Langlands.Stabilization.Global.FiniteSlicesProof
import Langlands.Stabilization.Global.HeckeDiscreteProof
import Langlands.Stabilization.Global.HeckeExhaustionProof
import Langlands.Stabilization.Global.HeckeJointProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.HeckeMultiplicityProof
import Langlands.Stabilization.Global.HeckeOrdinaryProof
import Langlands.Stabilization.Global.HeckePartitionProof
import Langlands.Stabilization.Global.HeckeSplitProof
import Langlands.Stabilization.Global.InfiniteSlicesProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.RestrictedHeckeProof
import Langlands.Stabilization.Spectral.AdelicHeckeTestProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.StandardModel.FinitePlaceProductProof

/-! # Applying the discrete comparison theorems -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 5000000
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.StandardModel
open Langlands.Stabilization Langlands.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w q t z k i p b m y v' p' r' g' d' w' m' n'

private theorem comparisonTools : AssemblyTheorems.{k,v',p',r',g',d',w',m',n'} where
  transfer := sliceTransfer
  matchesAt := sliceMatches
  assemble := globalAssembly
  products := sliceProducts
  factors := sliceFactorsStatement
  operators := sliceOperators
  action := localAction
  range := localRange
  bounds := sliceBounds
  trace := sliceTrace
  joint := jointMatches
  values := packetValues
  pureFactors := pureFactors
  productTrace := productTrace
  span := jointSpan
  algebra := symmetricAlgebra
  levels := heckeLevels
  kernels := heckeKernels
  symmetric := symmetricKernels
  tests := adelicHeckeTest
  partition := heckePartition
  discrete := heckeDiscrete
  fixed := fixedRadius
  jointTrace := heckeJoint
  ordinary := heckeOrdinary
  split := heckeSplit
  packet := packetComparison
  matching := traceMatch
  equivalence := traceEquivalence
  sum := sumEquivalence
  hecke := heckeEquivalence
  projection := packetProjection
  exhaustion := heckeExhaustion
  multiplicity := heckeMultiplicity

private theorem localTools : LocalAssemblyTheorems.{k,v',p',r',g',d',w',m',n'} where
  assembly := comparisonTools
  onSlices := sliceAssembly
  models := adelicModels
  smooth := smoothFactors
  actions := sliceAction
  hilbert := restrictedHilbert
  packet := packetAction
  uniform := uniformRange
  family := sliceFamily
  compact := compactSlices
  norm := sliceL1
  adelic := adelicSlices
  tests := placeTests
  infinite := infiniteSlices
  bounded := boundedSlices
  level := levelSlices
  finite := finiteSlices
  product := finitePlaceProduct
  restricted := restrictedHecke

theorem assemblyResults : AssemblyResultsStatement.{r,u,v,w,q,t,z,k,i,p,b,m,y,v',p',r',g',d',w',m',n'} := by
  intro hmw hd
  exact simpleAssembly hmw hd simpleInputs localAssembly localTools principalMatching principalSystem

end Langlands.Endoscopy.GlobalPacket.Exhaustion
