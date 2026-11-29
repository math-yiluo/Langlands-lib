import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicIrreducibleSubrepresentationFormSpectrumProof
import Langlands.Global.SquareIntegrableFormFiniteProjectionProof

/-! # The whole-group parabolic spectrum -/

set_option autoImplicit false

namespace Langlands.Global

/-- For a presented standard parabolic `p : P ⟶ G` that is an isomorphism, its wave
packet space on `[G]` equals the discrete spectrum of the canonical right regular action. -/
theorem groupParabolicSpectrum : GroupParabolicSpectrumStatement :=
  groupParabolicSpectrum_of_reduction
    squareIntegrableFormFiniteProjection irreducibleSubrepresentationFormSpectrum

end Langlands.Global
