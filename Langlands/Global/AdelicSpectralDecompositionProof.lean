import Langlands.Global.AdelicSpectralDecompositionReduction
import Langlands.Global.AdelicGroupParabolicSpectrumProof
import Langlands.Global.AdelicRelativeWavePacketAssociationProof
import Langlands.Global.AdelicRelativeWavePacketCompletenessProof
import Langlands.Global.AdelicRelativeWavePacketOrthogonalityProof

/-! # Langlands' spectral decomposition of `L²([G])`

`spectralDecomposition` proves `SpectralDecompositionStatement` (Getz–Hahn Theorem 10.5.1) by
applying `spectralDecomposition_of_reduction` to the orthogonality, association and completeness
of wave packets and to the parabolic spectrum of `G`. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Langlands' spectral decomposition of `L²([G])` (Getz–Hahn Theorem 10.5.1; Arthur 2005,
Theorem 7.2). -/
theorem spectralDecomposition : SpectralDecompositionStatement :=
  spectralDecomposition_of_reduction relativeWavePacketOrthogonality relativeWavePacketAssociation
    relativeWavePacketCompleteness groupParabolicSpectrum

end Langlands.Global
