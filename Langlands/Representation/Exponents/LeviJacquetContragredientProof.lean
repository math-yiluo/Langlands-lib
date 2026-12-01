import Langlands.Representation.Exponents.LeviJacquetContragredientFromInputsProof
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityProof

/-! # Jacquet modules of contragredients for represented parabolics

Renard 2026, VI.9.6 Theorem (VI.9.6.2) (printed p.201 / PDF p.207): for every pair of
actual rational parabolics `P = MN` and `P̄ = M N̄` with the same Levi and
`P(F) ∩ P̄(F) = M(F)`, the functors `π ↦ r_{P̄}^G(π̃)` and `π ↦ (r_P^G π)~` on smooth
representations of `G(F)` with carriers in `v` are naturally isomorphic.

The proof applies `leviJacquetContragredientFromInputs` to the published proofs of its
four premises.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.6 Theorem (VI.9.6.2): for every actual rational parabolic `P = MN` and
every actual rational parabolic `P̄ = M N̄` with the same Levi and `P(F) ∩ P̄(F) = M(F)`,
`r_{P̄}^G(π̃) ≅ (r_P^G π)~` naturally in the smooth representation `π` of `G(F)` with
carrier in `Type v`. -/
theorem leviJacquetContragredient : LeviJacquetContragredientStatement.{u, v} :=
  leviJacquetContragredientFromInputs.{u, v}
    parabolicDynamic.{u}
    oppositeDynamicParabolicUniqueness.{u}
    RationalPointFamily.uniformCompressionStabilization.{u, v}
    Dynamic.leviAdjointDeterminantReciprocity.{u}

end Langlands.Aubert.General.RepresentedParabolic
