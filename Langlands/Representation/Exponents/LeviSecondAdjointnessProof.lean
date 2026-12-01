import Langlands.Representation.Exponents.LeviSecondAdjointnessFromInputsProof
import Langlands.Representation.Exponents.UniformCompressionStabilization
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.OppositeParabolicUniquenessProof
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof

/-! # Bernstein's second adjointness for represented parabolics

Renard 2026, VI.9.6 Theorem (VI.9.6.1) (printed p.201 / PDF p.207): normalized
induction `i_P^G` is left adjoint to normalized Jacquet restriction `r_{P̄}^G`, for every
pair of actual rational parabolics `P = MN` and `P̄ = M N̄` with the same Levi and
`P(F) ∩ P̄(F) = M(F)`, on smooth representations with carriers in `max u v`.

The proof applies `leviSecondAdjointnessFromInputs` to the published proofs of its seven
premises.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.9.6 Theorem (VI.9.6.1), second adjointness: for every actual rational
parabolic `P = MN` and every actual rational parabolic `P̄ = M N̄` with the same Levi and
`P(F) ∩ P̄(F) = M(F)`, normalized induction `i_P^G` is left adjoint to normalized
Jacquet restriction `r_{P̄}^G` on smooth representations with carriers in `max u v`. -/
theorem leviSecondAdjointness : LeviSecondAdjointnessStatement.{u, v} :=
  leviSecondAdjointnessFromInputs.{u, v}
    parabolicDynamic.{u}
    oppositeDynamicParabolicUniqueness.{u}
    RationalPointFamily.uniformCompressionStabilization.{u, max u v}
    Dynamic.leviAdjointDeterminantReciprocity.{u}
    RationalPointFamily.rationalReductiveUnimodularity.{u}
    standardCocharacter.{u}
    arbitraryParabolicQuotientCompact.{u}

end Langlands.Aubert.General.RepresentedParabolic
