import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof
import Langlands.Representation.Archimedean.RealUnitaryHermitianParameterProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryPairFactorConjugationRealReduction

/-!
# Conjugation of the archimedean pair factors of unitarizable pairs

This module assembles `UnitaryPairFactorConjugationStatement`. The complex half is
`unitaryPairFactorConjugationFor_complex`. The real half is
`unitaryPairFactorConjugationFor_real_of`, applied to the uniqueness of the Langlands data of
`GL_n(ℝ)` (`realLanglandsQuotientUnique`) and to the Hermitian symmetry of the Langlands
parameter of a unitarizable module (`realUnitaryLanglandsParameterHermitian`).
-/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean

/-- `UnitaryPairFactorConjugationStatement` from the Hermitian symmetry of the Langlands
parameters of unitarizable irreducible admissible `GL_n(ℝ)`-modules. -/
theorem unitaryPairFactorConjugation_of_hermitian
    (hH : RealUnitaryLanglandsParameterHermitianStatement.{0}) :
    UnitaryPairFactorConjugationStatement :=
  ⟨unitaryPairFactorConjugationFor_real_of realLanglandsQuotientUnique.{0} hH,
    unitaryPairFactorConjugationFor_complex⟩

/-- The complex conjugation of the archimedean Rankin–Selberg `L`- and `ε`-factors of pairs of
unitarizable irreducible admissible modules of `GL_n(F)` and `GL_t(F)`, `F = ℝ` or `ℂ`. -/
theorem unitaryPairFactorConjugation : UnitaryPairFactorConjugationStatement :=
  unitaryPairFactorConjugation_of_hermitian realUnitaryLanglandsParameterHermitian.{0}

end Langlands.NormalizedIntertwining.Archimedean
