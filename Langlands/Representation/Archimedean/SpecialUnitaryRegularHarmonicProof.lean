import Langlands.Representation.Archimedean.SpecialUnitaryRegularHarmonicForms
import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickProof

/-!
# Harmonic forms with regular coefficients for `SU(p, n - p)` are concentrated in degree `p (n - p)`

This module proves `SpecialUnitaryRegularHarmonicStatement`. The module
`SpecialUnitaryRegularHarmonicForms` derives it from Weyl's unitary trick
(`specialUnitaryRegularHarmonic_of_unitaryTrick`), and the module
`SpecialLinearUnitaryTrickProof` proves the unitary trick (`specialLinearUnitaryTrick`).
-/

set_option autoImplicit false

namespace Langlands.Archimedean

/-- **Harmonic forms with regular coefficients for `SU(p, n - p)`.** Let `p ≤ n`. For an irreducible
finite-dimensional representation of `𝔰𝔩_n(ℂ)` of regular highest weight, an alternating
`i`-form on `𝔰𝔩_n(ℂ)` that vanishes on `𝔨` and is killed by the Koszul differentials `∂`, `∂̄`
of `𝔭⁺`, `𝔭⁻` and by the contractions `∂^♮`, `∂̄^♮` is zero unless `i = p (n - p)`. -/
theorem specialUnitaryRegularHarmonic : SpecialUnitaryRegularHarmonicStatement :=
  specialUnitaryRegularHarmonic_of_unitaryTrick specialLinearUnitaryTrick

end Langlands.Archimedean
