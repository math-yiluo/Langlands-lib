import Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageCharacterReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessProof

/-! # Local integrability of characters of determinant preimages

Harish-Chandra's local integrability theorem (1999, Theorem 16.3) for the open subgroups
`det⁻¹(N)` of `GL_n(F)`, obtained from the reduction to the Lie algebra of
`DeterminantPreimageCharacterReduction` and its two Lie-algebra inputs: subgroup Fourier
regularity and subgroup characteristic conic finiteness. -/

namespace Langlands.BaseChange

universe u uV

/-- Characters of irreducible admissible representations of `det⁻¹(N) ⊆ GL_n(F)` are given by
locally integrable functions, locally constant near the elements regular semisimple in
`GL_n(F)`. -/
theorem determinantPreimageCharacterLocalIntegrability :
    DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV} :=
  determinantPreimageCharacterFromLie.{u, uV}
    Langlands.HarmonicAnalysis.lieAlgebraSubgroupFourierRegularity.{u, u}
    Langlands.HarmonicAnalysis.localAlgebraSubgroupCharacteristicConicFiniteness.{u, u}

end Langlands.BaseChange
