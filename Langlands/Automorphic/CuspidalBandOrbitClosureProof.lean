import Langlands.Automorphic.CuspidalBandOrbitClosure
import Langlands.Automorphic.CuspidalHilbertOrbitCoefficientProof

/-!
# Archimedean translates in the Hilbert-band closure of the source

A proof of `Langlands.Automorphic.CuspidalBandOrbitClosureStatement`: the Library's reduction
`cuspidalBandOrbitClosureReduction` applied to the smooth scalar-coefficient theorem
`cuspidalHilbertOrbitCoefficient`. See the paired Markdown.
-/

universe u

namespace Langlands.Automorphic

/-- **Archimedean band orbit closure.** For every actual cuspidal operator realization `T` of
`GL_{r+1}` over a number field (with compact adele quotient) whose central character is
unitary, every archimedean translate of an original vector of `T`, taken as a vector of the
determinant-band `L²` space, lies in the closure of the band image of the original vectors. -/
theorem cuspidalBandOrbitClosure : CuspidalBandOrbitClosureStatement.{u} :=
  cuspidalBandOrbitClosureReduction cuspidalHilbertOrbitCoefficient

end Langlands.Automorphic
