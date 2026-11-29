import Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesReduction
import Langlands.Representation.Exponents.SquareIntegrableNormalizedTemperedProof
import Langlands.Representation.Exponents.LeviInductionNormalizedTemperedProof
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Exponents.TemperedSquareIntegrableUnitaryPartProof

/-! # Proof of the VII.2.6 existence assertion

Renard VII.2.6, Theorem, first assertion (printed p.231 / PDF p.237): an irreducible
smooth representation of `G(F)` is tempered if and only if it embeds into the normalized
parabolic induction of an irreducible representation of a Levi subgroup that is
square-integrable modulo the center. The published reduction
`temperedIrreducibleDiscreteSeries_of_inputs` derives the statement from four published
propositions; this module supplies their published proofs.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- **Renard VII.2.6, Theorem, first assertion.** An irreducible smooth representation
`π` of `G(F)` is normalized-exponent tempered if and only if there are an actual rational
parabolic `p : P ⟶ G` with rational Levi `l : M ⟶ P` and matching unipotent radical, an
irreducible smooth representation `σ` of `M(F)` that is square-integrable modulo the
center for every Haar measure, and an injective intertwiner from `π` into the normalized
induction of `σ`. -/
theorem temperedIrreducibleDiscreteSeries :
    TemperedIrreducibleDiscreteSeriesStatement.{u, v} :=
  temperedIrreducibleDiscreteSeries_of_inputs squareIntegrableNormalizedTempered
    leviInductionNormalizedTempered arbitraryParabolicQuotientCompact
    temperedSquareIntegrableUnitaryPart

end Langlands.Aubert.General.RepresentedParabolic
