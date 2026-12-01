import Langlands.Representation.Exponents.LeviJacquetOppositePairingStructure
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.Representation.Exponents.PresentationConeContractionProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # Renard VI.9.6, Proposition: the pairing between opposite Jacquet modules

This module proves `LeviJacquetOppositePairingStatement` (Renard 2026, VI.9.6, the
Proposition following the two Theorems) at arbitrary independent field and carrier
universes, by applying the reduction `leviJacquetOppositePairing_of_structure` to the
proved parabolic dynamic statement, VI.9.1 uniform compression stabilization, relative
root reflection existence, central split torus characters and the presentation cone
contraction (Renard V.5.2 (iii)).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.6, Proposition: for opposite represented parabolics `P = MN` and
`P̄ = M N̄` and every smooth representation `π` of `G(F)`, there is an isomorphism
`r_{P̄}^G(π̃) ≅ (r_P^G π)~` of smooth representations of `M(F)` whose pairing satisfies
(VI.9.6.4) and (VI.9.6.5) for every split component and compatible root presentation. -/
theorem leviJacquetOppositePairing :
    LeviJacquetOppositePairingStatement.{u, v} :=
  leviJacquetOppositePairing_of_structure parabolicDynamic
    RationalPointFamily.uniformCompressionStabilization
    relativeRootReflectionExistence centralSplitTorusCharacter presentationConeContraction

end Langlands.Aubert.General.RepresentedParabolic
