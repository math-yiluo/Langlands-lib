import Langlands.Representation.Archimedean.SpecialUnitaryRegularLaplacian
import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickProof
import Langlands.Representation.Archimedean.SpecialUnitaryRegularHarmonicProof

/-!
# Regular-coefficient cohomology vanishing for `SU(p, n - p)`

Weyl's unitary trick and harmonic concentration in degree `p (n - p)` supply
the two inputs to the Laplacian reduction.
-/

set_option autoImplicit false

namespace Langlands.Archimedean

/-- For `SU(p, n - p)`, the relative Lie algebra cohomology of an irreducible
admissible unitarizable `(𝔤, K)`-module with irreducible finite-dimensional
coefficients of regular highest weight vanishes outside degree `p (n - p)`. -/
theorem specialUnitaryRegularVanishing : SpecialUnitaryRegularVanishingStatement :=
  specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic
    specialLinearUnitaryTrick specialUnitaryRegularHarmonic

end Langlands.Archimedean
