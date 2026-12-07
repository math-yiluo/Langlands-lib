import Langlands.Global.AdelicEisensteinConstantTermWeakApproximationAssembly
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicEisensteinUniformTemperednessProof
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.LocalWavePacketNormBoundReduction
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.LocalWavePacketStandardLimitProof
import Langlands.Global.LocalWavePacketStandardReductionProof
import Langlands.Global.AdelicEisensteinPointwiseContinuationProof
import Langlands.Global.AdelicTruncatedEisensteinUniformAsymptoticsReduction
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # Approximation of the constant term of Eisenstein series by weak constant terms on cones

`eisensteinConstantTermWeakApproximation` proves
`EisensteinConstantTermWeakApproximationStatement` (Delorme 2023, the bound for `E_Q − E^w_Q`
in the proofs of Lemmas 5.1–5.3). The assembly theorem
`eisensteinConstantTermWeakApproximationAssembly` reduces it to four analytic statements; three
are Library theorems, and the fourth, the continuation of Eisenstein series near the imaginary
axis, follows from Lapid's Proposition 6. Proposition 6 is obtained from Lapid's Proposition 2
for smooth wave packets, and Proposition 2 from Lapid's Proposition 1 for holomorphic families
uniformly in the central parameter, `localTruncatedEisensteinFamilyUniformAsymptotics`. -/

namespace Langlands.Global

/-- The constant-term cone approximation, given Lapid's Proposition 6. -/
theorem eisensteinConstantTermWeakApproximation_of_imaginaryAxisHolomorphy
    (hHolo : EisensteinImaginaryAxisHolomorphyStatement) :
    EisensteinConstantTermWeakApproximationStatement :=
  eisensteinConstantTermWeakApproximationAssembly intertwiningSquareIntegrableExpansion
    (eisensteinImaginaryContinuationBridge eisensteinMeromorphicContinuation hHolo
      eisensteinAbsoluteConvergence)
    eisensteinUniformTemperedness eisensteinJointRootHyperplane

/-- Lapid's Proposition 6, given Lapid's Proposition 2 for smooth wave packets under local
regularity. -/
private theorem eisensteinImaginaryAxisHolomorphy_of_localWavePacketInnerProduct
    (hA : LocalWavePacketInnerProductStatement) : EisensteinImaginaryAxisHolomorphyStatement :=
  eisensteinImaginaryAxisHolomorphyReduction eisensteinJointRootHyperplane
    (boundedWavePacketNormBound_of_local
      (localWavePacketNormBoundReduction hA intertwiningSquareIntegrableExpansion
        intertwiningImaginaryUnitarity inducedInnerProductGram)
      inducedInnerProductSesquilinear)
    iwasawaCompatibleMeasureExistence

/-- Lapid's Proposition 2 for smooth wave packets under local regularity, given Lapid's
Proposition 1 for holomorphic families uniformly in the central parameter. -/
private theorem localWavePacketInnerProduct_of_uniformAsymptotics
    (hP1 : LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement) :
    LocalWavePacketInnerProductStatement :=
  localWavePacketInnerProduct_of_standardInputs
    (localTruncatedEisensteinFamilyUniformInnerProduct_of_asymptotics hP1)
    wavePacketMainTermLimit eisensteinPointwiseContinuation eisensteinJointRootHyperplane
    intertwiningSquareIntegrableExpansion truncatedWavePacketStandardization

/-- The constant-term cone approximation, given Lapid's Proposition 1 for holomorphic families
uniformly in the central parameter. -/
theorem eisensteinConstantTermWeakApproximation_of_uniformAsymptotics
    (hP1 : LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement) :
    EisensteinConstantTermWeakApproximationStatement :=
  eisensteinConstantTermWeakApproximation_of_imaginaryAxisHolomorphy
    (eisensteinImaginaryAxisHolomorphy_of_localWavePacketInnerProduct
      (localWavePacketInnerProduct_of_uniformAsymptotics hP1))

/-- **Approximation of the constant term of Eisenstein series by weak constant terms on cones**
(`EisensteinConstantTermWeakApproximationStatement`). For `φ ∈ A^2_P`, a proper standard
parabolic `Q = Q_J`, an aperture `δ > 0`, a threshold `t` and compact sets `C` of coordinates and
`Ω ⊆ G(𝔸)`, there are finitely many smooth coefficients `c_k` and functions `Φ_k` that transform
through `H_Q` under translation by `V_k` and are bounded by
`B sqrt(siegelModulus b) σ(z b ω)^m` on the weak simple-root chamber, such that
`E(i e(x))_Q(z b ω) - ∑_k c_k(x) Φ_k(x, z b ω)` is bounded by
`B sqrt(siegelModulus b) e^{-εR}` for `x ∈ C`, `z ∈ A_G`, `b` in that chamber, `ω ∈ Ω` and every
`R` with `|log |β(b)|| ≤ R` for all simple roots `β` and `δ R ≤ log |α(b)|` for the simple roots
`α ∉ J`. -/
theorem eisensteinConstantTermWeakApproximation :
    EisensteinConstantTermWeakApproximationStatement :=
  eisensteinConstantTermWeakApproximation_of_uniformAsymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics

end Langlands.Global
