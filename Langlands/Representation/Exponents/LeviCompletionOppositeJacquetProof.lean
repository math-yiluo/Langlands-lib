import Langlands.Representation.Exponents.LeviCompletionStructure
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Renard VI.9.7: the completion of the opposite Jacquet module

This module proves `LeviCompletionOppositeJacquetStatement` (Renard 2026, VI.9.7,
Theorem) at arbitrary independent field and carrier universes, by applying the
reduction `leviCompletionOppositeJacquet_of_structure` to the proved parabolic
dynamic statement and the proved VI.9.1 uniform compression stabilization.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.7, Theorem: for opposite represented parabolics `P = MN` and
`P̄ = M N̄` and every smooth representation `π` of `G(F)`, the fixed part of the
completion `V̄^N` is isomorphic to the completion of the normalized opposite Jacquet
module `r_{P̄}^G(π)`, by maps whose components are the Jacquet classes of the
`K`-components and which are componentwise natural in `π`. -/
theorem leviCompletionOppositeJacquet :
    LeviCompletionOppositeJacquetStatement.{u, v} :=
  leviCompletionOppositeJacquet_of_structure parabolicDynamic
    RationalPointFamily.uniformCompressionStabilization

end Langlands.Aubert.General.RepresentedParabolic
