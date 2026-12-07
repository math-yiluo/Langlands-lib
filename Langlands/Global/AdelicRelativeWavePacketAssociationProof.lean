import Langlands.Global.AdelicRelativeWavePacketAssociationReduction
import Langlands.Global.AdelicEisensteinFunctionalEquationProof
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.AdelicEisensteinTruncationImaginaryInputs
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # Relative wave packets for associate parabolics

The reduction `relativeWavePacketAssociation_of_inputs` derives
`RelativeWavePacketAssociationStatement` from the functional equation of Eisenstein series,
finite square-integrable intertwining expansions and the continuation of Eisenstein series to a
neighbourhood of the imaginary axis. The first two are the Library theorems
`eisensteinFunctionalEquation` and `intertwiningSquareIntegrableExpansion`. The third is the
middle component of `eisensteinTruncationImaginaryInputs_of_uniformAsymptotics`, applied to the
Library theorem `localTruncatedEisensteinFamilyUniformAsymptotics` (Lapid's Proposition 1 for
holomorphic families, uniformly in the central parameter). -/

set_option autoImplicit false

namespace Langlands.Global

/-- Let `P = M U` and `Q = M' V` be presented standard parabolics of `G` above a minimal parabolic
`p₀` with `IsIwasawaCompact p₀ K`. Let `w` be a rational point and `c : M' → M` with
`IsWeylConjugation p l q l' w c` (so `w M w⁻¹ = M'`), and let `Θ` be a relative wave packet of `P`
(a function on `G(𝔸)`). Then every `f ∈ L²([G])` with `f = Θ ∘ out` almost everywhere lies in
`parabolicSpectrum` for `Q`, the closed span in `L²([G])` of the classes of the relative wave
packets of `Q`. The statement is one-way, from `P` to `Q`. -/
theorem relativeWavePacketAssociation : RelativeWavePacketAssociationStatement :=
  relativeWavePacketAssociation_of_inputs eisensteinFunctionalEquation.{0}
    intertwiningSquareIntegrableExpansion
    (eisensteinTruncationImaginaryInputs_of_uniformAsymptotics
      localTruncatedEisensteinFamilyUniformAsymptotics).2.1

end Langlands.Global
