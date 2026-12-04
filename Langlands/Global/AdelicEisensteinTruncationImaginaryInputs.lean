import Langlands.Global.LocalWavePacketNormBoundReduction
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction
import Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyReduction
import Langlands.Global.AdelicParabolicSliceAutomorphyProof
import Langlands.Global.AdelicFullSourceBruhatContinuationReduction
import Langlands.Global.AdelicEisensteinImaginaryConstantTermProof
import Langlands.Global.AdelicEisensteinProperSourceBruhatExponentProof
import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.AdelicEisensteinConstantTermWeakApproximationAssembly
import Langlands.Global.AdelicEisensteinWeakConstantTermApproximationReduction
import Langlands.Global.AdelicEisensteinConstantTermDecayProof
import Langlands.Global.AdelicEisensteinImaginaryJointContinuityReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicWavePacketChamberDecayReduction
import Langlands.Global.AdelicStandardParabolicConeHeightProof
import Langlands.Global.AdelicSiegelChamberHeightComparisonProof
import Langlands.Global.AdelicEisensteinUniformTemperednessProof
import Langlands.Global.LocalWavePacketStandardLimitProof
import Langlands.Global.LocalWavePacketStandardReductionProof
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction

/-! # Imaginary-axis inputs to the truncation estimate from the local packet pairing -/

set_option autoImplicit false

namespace Langlands.Global

/-- The local inner product formula for smooth Eisenstein packets implies all three
imaginary-axis inputs to the characteristic-to-regularized truncation estimate. -/
def EisensteinTruncationImaginaryInputsStatement : Prop :=
  LocalWavePacketInnerProductStatement →
    EisensteinWeakBruhatConstantTermStatement ∧
      EisensteinImaginaryContinuationStatement ∧ WavePacketSiegelDecayStatement

/-- The norm bound and imaginary holomorphy give imaginary continuation. The relative
continuation then gives the full-source terms of the weak Bruhat formula. The same
global continuation gives the weak cone approximation used in packet decay. -/
theorem eisensteinTruncationImaginaryInputs : EisensteinTruncationImaginaryInputsStatement := by
  intro hPair
  have hNorm : LocalWavePacketNormBoundStatement := localWavePacketNormBoundReduction hPair
    intertwiningSquareIntegrableExpansion intertwiningImaginaryUnitarity inducedInnerProductGram
  have hHolo : EisensteinImaginaryAxisHolomorphyStatement := eisensteinImaginaryAxisHolomorphyReduction
    eisensteinJointRootHyperplane.{0} (boundedWavePacketNormBound_of_local hNorm inducedInnerProductSesquilinear)
    iwasawaCompatibleMeasureExistence
  have hCont : EisensteinImaginaryContinuationStatement :=
    eisensteinImaginaryContinuationBridge eisensteinMeromorphicContinuation.{0} hHolo eisensteinAbsoluteConvergence
  have hRel : RelativeEisensteinImaginaryContinuationStatement := relativeEisensteinImaginaryContinuationReduction
    hHolo (relativeEisensteinHolomorphyAutomorphyReduction parabolicSliceAutomorphyCriterion)
  have hWB : EisensteinWeakBruhatConstantTermStatement := eisensteinWeakBruhatReduction
    (fullSourceBruhatContinuationReduction intertwiningSquareIntegrableExpansion hRel)
    eisensteinProperSourceBruhatExponent eisensteinImaginaryConstantTerm automorphicExponentDecomposition.{0}
  have hWeak : EisensteinWeakConstantTermApproximationStatement := eisensteinWeakConstantTermApproximationReduction
    eisensteinConstantTermDecay (eisensteinConstantTermWeakApproximationAssembly
      intertwiningSquareIntegrableExpansion hCont eisensteinUniformTemperedness eisensteinJointRootHyperplane.{0})
  have hDecay : WavePacketSiegelDecayStatement := wavePacketSiegelDecay_of_jointRootHyperplane
    eisensteinJointRootHyperplane.{0} (wavePacketChamberDecayReduction hWeak eisensteinUniformTemperedness
      ⟨standardParabolicConeHeight, siegelChamberHeightComparison⟩)
  exact ⟨hWB, hCont, hDecay⟩

/-- `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` supplies, at one suitable
maximal Iwasawa compact, the uniform pairing asymptotics for compact sets of imaginary
parameter pairs with equal central components; the exponential error bound is asserted at
those pairs where every coroot denominator of the finite main term is nonzero. Separately, for
compact sets of spectral parameters in the domain of holomorphy and truncation parameters
beyond a threshold, it supplies joint almost-everywhere strong measurability and locally uniform
fibrewise `L²` bounds for the truncated holomorphic families on the norm-one quotient. The
reduction `localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics` adds the
truncation projection property. The standard packet limit then applies to both families. -/
theorem eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
    (hAsym : LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement) :
    EisensteinWeakBruhatConstantTermStatement ∧
      EisensteinImaginaryContinuationStatement ∧ WavePacketSiegelDecayStatement :=
  eisensteinTruncationImaginaryInputs (localWavePacketInnerProduct_of_standardInputs
    (localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics hAsym)
    wavePacketMainTermLimit eisensteinPointwiseContinuation.{0} eisensteinJointRootHyperplane.{0}
    intertwiningSquareIntegrableExpansion truncatedWavePacketStandardization)

end Langlands.Global
