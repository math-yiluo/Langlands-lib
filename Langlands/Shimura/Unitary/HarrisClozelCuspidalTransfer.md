# Global transfer from the cuspidal matching traces

`transfer_of_cuspidalMatchingTraces` proves `HasGlobalTransfer` (module
`Langlands.Shimura.Unitary.HarrisClozelSpectralTransfer`) for a cuspidal realization
`S` that is trivial on the split centre. It also assumes a presentation `P` with
irreducible local components, square integrable at the two division places `v ≠ w`
and supercuspidal at `v`. The trace data are a division algebra trace datum `C`
with cuspidal matching traces (`HasCuspidalMatchingTraces`), and local division
algebras `Δ₁`, `Δ₂` of dimension `(r + 1)²` with Haar measures. The proof uses these
statements as hypotheses:

- `CentralSplitTorusCharacterStatement`;
- `DivisionAlgebraUnitsCompactQuotientStatement`;
- `GroupSchemeCompactQuotientL2DecompositionStatement`;
- `GroupSchemeL2RestrictedTraceFactorizationStatement`;
- `GeneralLinearDiscreteCuspidalHeckeIsolationStatement`;
- `DivisionAlgebraHeckeClassFinitenessStatement`;
- `ArchimedeanUnitaryTraceClassStatement`;
- `ArchimedeanUnitaryCharacterSeparationStatement`;
- `JacquetLanglandsCharZeroStatement`;
- `JacquetLanglandsMatchingTraceStatement`;
- `SupercuspidalCoefficientDivisionMatchingStatement`.

The cuspidal realization is trivial on the split centre, so its forms descend to the
positive rational quotient
(`DiscreteHeckeIsolation.hasPositiveDescent_of_isTrivialOnSplitCentre`). Positive
descent identifies the band completion with the canonical cuspidal closure
(`exists_canonicalRealizationCompletion`). That closure is irreducible
(`DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure`) and
cuspidal (`cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule`), so the
matrix cuspidal Hilbert sum can include it as a summand
(`CanonicalL2.exists_canonicalCuspidalHilbertSum_mem`). Compactness of the division
quotient gives the Hilbert sum on the division side
(`CanonicalL2.exists_isHilbertSum_irreducible_canonicalL2`). Restricted trace
factorization supplies local factors and their occurrences for the summands on both
sides.

The common spherical class on the matrix side contains only the original cuspidal
summand (`eq_index_of_same_sphericalCharacters`). The common spherical and
archimedean class on the division side is finite (`finite_matchingInfiniteClass`).
At each place of the finite exceptional set the completed algebra is a division
algebra (at `v` and `w`) or a matrix algebra (elsewhere). The local Jacquet–Langlands correspondence gives completed pairs at `v` and `w`
(`exists_completionJacquetLanglandsPair`), transported to the local factors of the
matrix summand. The spectral selection (`exists_matchingCuspidalFiniteSpectra`) then
uses the supercuspidal coefficient at `v`. It selects one division summand whose
finite local factors all match in the completion charts and whose archimedean factor
is unitarily equivalent to that of the matrix summand. `transfer_of_spectralMatch`
concludes.
