import Langlands.Global.AdelicSpectralTransformReduction
import Langlands.Global.AdelicImaginaryIntertwiningExistence
import Langlands.Global.AdelicSymmetricFamilyDensity
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicSymmetricFamilyGram
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicInducedRestrictionMemLp
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicEisensteinImaginaryHolomorphyReduction
import Langlands.Global.AdelicEisensteinJointRootHyperplaneProof
import Langlands.Global.BoundedWavePacketReduction
import Langlands.Global.LocalWavePacketNormBoundReduction
import Langlands.Global.AdelicInducedInnerProductGramProof
import Langlands.Global.InducedInnerProductSesquilinearProof
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicLocalWavePacketStatement
import Langlands.Global.AdelicLocalWavePacketProof
import Langlands.Global.AdelicWavePacketTranslationProof

/-! # The unitary spectral transform

`spectralTransform` proves `SpectralTransformStatement` (Arthur 2005, Theorem 7.2 (b), in the
form of Getz–Hahn (10.22)–(10.24)). It applies the reduction `spectralTransformReduction` to its
five inputs, each obtained from Library theorems: the existence of `M(w, λ)` on the imaginary
axis, the density of smooth compactly supported families in Arthur's space `L̂`, continuations
of Eisenstein series holomorphic near the imaginary axis (from Lapid's Proposition 6), the Gram
identity for wave packets (from Lapid's Proposition 2) and the approximation of right translates
of wave packets. Lapid's Propositions 2 and 6 are both derived here from Lapid's Proposition 2
for smooth wave packets under local regularity, `localWavePacketInnerProduct`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Lapid's Proposition 6 (`EisensteinImaginaryAxisHolomorphyStatement`), from Lapid's
Proposition 2 for smooth wave packets under local regularity through the norm bound (19) of
Lapid's Lemma 10. -/
private theorem spectralTransform_imaginaryAxisHolomorphy :
    EisensteinImaginaryAxisHolomorphyStatement :=
  eisensteinImaginaryAxisHolomorphyReduction eisensteinJointRootHyperplane
    (boundedWavePacketNormBound_of_local
      (localWavePacketNormBoundReduction localWavePacketInnerProduct
        intertwiningSquareIntegrableExpansion intertwiningImaginaryUnitarity
        inducedInnerProductGram)
      inducedInnerProductSesquilinear)
    iwasawaCompatibleMeasureExistence

/-- **Arthur 2005, Theorem 7.2 (b); Getz–Hahn (10.22)–(10.24).** The operators `M(w, λ)` exist
on the imaginary axis as operators between the Hilbert spaces `H_P`, and for every such choice
the map `(F_P)_P ↦ ∑_P n_P⁻¹ ∫ E(F_P(λ), λ) dλ` on smooth compactly supported families extends
to a linear isometry from Arthur's space `L̂` into `L²(G(F) \ G(𝔸))` whose range is closed and
invariant under right translation by `G(𝔸)`. -/
theorem spectralTransform : SpectralTransformStatement :=
  spectralTransformReduction
    (imaginaryIntertwiningExistenceBridge intertwiningImaginaryUnitarity inducedRestrictionMemLp)
    (symmetricFamilyDensityBridge intertwiningImaginaryUnitarity intertwiningCocycle.{0}
      intertwiningSquareIntegrableExpansion inducedRestrictionMemLp
      intertwiningRepresentativeIndependence)
    (eisensteinImaginaryContinuationBridge eisensteinMeromorphicContinuation.{0}
      spectralTransform_imaginaryAxisHolomorphy eisensteinAbsoluteConvergence.{0})
    (symmetricFamilyGramBridge (wavePacketInnerProduct_of_local localWavePacketInnerProduct)
      intertwiningSquareIntegrableExpansion inducedRestrictionMemLp)
    wavePacketTranslation

end Langlands.Global
