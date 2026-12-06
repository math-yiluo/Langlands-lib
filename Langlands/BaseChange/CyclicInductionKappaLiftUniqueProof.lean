import Langlands.BaseChange.CyclicInductionKappaLiftUniqueReduction
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction
import Langlands.BaseChange.SubgroupCharacter.DeterminantPreimageCharacterReduction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessProof

/-!
# Uniqueness of `κ`-lifts

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
3.11, Corollary: an irreducible admissible representation of `GL_m(E)` has at most one `κ`-lift
up to isomorphism, for a cyclic extension `E/F` of any ramification. This module proves
`CyclicInductionKappaLiftUniqueStatement` by discharging the two local integrability hypotheses
of `cyclicInductionKappaLiftUniqueFromLocalIntegrability`. See the paired Markdown.
-/

set_option autoImplicit false

namespace Langlands.BaseChange

open HarmonicAnalysis

/-- The `κ`-twisted characters of irreducible admissible representations of `GL_n(F)`, `n ≥ 1`,
are given by functions that are locally constant on the regular semisimple set. Local
integrability of the characters of the subgroups `det⁻¹(N)` follows from Fourier regularity and
conic finiteness for subgroups of units, and Clifford theory for `det⁻¹(ker κ)` passes it to the
`κ`-twisted characters. -/
private theorem positiveRankKappaTwistedLocalIntegrability.{u, uV} :
    KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, uV} := by
  intro F _ _ _ _ _ n _ κ
  exact kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage
    (determinantPreimageCharacterFromLie lieAlgebraSubgroupFourierRegularity
      localAlgebraSubgroupCharacteristicConicFiniteness) F n κ

/-- Henniart–Herb 3.11, Corollary: two irreducible admissible `κ`-lifts of the same irreducible
admissible representation of `GL_m(E)` are isomorphic, for every cyclic extension `E/F`. -/
theorem cyclicInductionKappaLiftUnique.{u, v, uV, uV', uW} :
    CyclicInductionKappaLiftUniqueStatement.{u, v, uV, uV', uW} :=
  cyclicInductionKappaLiftUniqueFromLocalIntegrability
    positiveRankKappaTwistedLocalIntegrability positiveRankKappaTwistedLocalIntegrability

end Langlands.BaseChange
