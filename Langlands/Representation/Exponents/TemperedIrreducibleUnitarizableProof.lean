import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesReduction
import Langlands.Representation.Exponents.SquareIntegrableNormalizedTemperedProof
import Langlands.Representation.Exponents.LeviInductionNormalizedTemperedProof
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Exponents.TemperedSquareIntegrableUnitaryPartProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof

/-! # Proof of the VII.2.6 Corollary

Renard VII.2.6, Corollary (printed p.232 / PDF p.238): an irreducible tempered
representation of `G(F)` is unitary, in the algebraic sense of `Langlands.IsUnitarizable`.
The published reduction `temperedIrreducibleUnitarizable_of_inputs` derives the statement
from six published propositions; this module supplies their published proofs.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- **Renard VII.2.6, Corollary.** Every irreducible normalized-exponent tempered smooth
representation of `G(F)` admits a positive definite invariant Hermitian form. -/
theorem temperedIrreducibleUnitarizable :
    TemperedIrreducibleUnitarizableStatement.{u, v} :=
  temperedIrreducibleUnitarizable_of_inputs squareIntegrableNormalizedTempered
    leviInductionNormalizedTempered arbitraryParabolicQuotientCompact
    temperedSquareIntegrableUnitaryPart RationalPointFamily.rationalReductiveUnimodularity
    standardCocharacter

end Langlands.Aubert.General.RepresentedParabolic
