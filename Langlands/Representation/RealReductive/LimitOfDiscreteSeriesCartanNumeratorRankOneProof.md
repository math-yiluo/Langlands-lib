# The signed ρ-cover numerator of a limit of discrete series in split rank at most one

Lean module: `Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorRankOneProof`.

This module proves `Langlands.RealReductive.LimitOfDiscreteSeriesCartanNumeratorRankOneStatement`
(module `LimitOfDiscreteSeriesCartanNumeratorReductionStatement`) for every `R`, as
`Langlands.RealReductive.limitOfDiscreteSeriesCartanNumeratorRankOne`, at the statement's
universe parameters `u`, `v`, `w`, with no added hypothesis.

## Statement

`LimitOfDiscreteSeriesCartanNumeratorRankOneStatement R` is
`R.HasSplitRankAtMostOne → LimitOfDiscreteSeriesCartanNumeratorStatement R`: part (a″) of
design-note item S14.5 for groups of split rank at most one. For a limit of discrete series of
compact Cartan data on `⁰G` and an elliptic θ-stable Cartan subalgebra `𝔥` of `G`, the regular
character times the Weyl denominator on the ρ-cover of the Cartan subgroup of `𝔥` is the signed
alternating sum over the Weyl group (Knapp, *Representation Theory of Semisimple Groups*, 1986,
proof of Theorem 12.26 (a), printed pp. 460–466).

## Proof

The proof is one application of
`limitOfDiscreteSeriesCartanNumeratorRankOne_of_compactCartanCharacter` (module
`LimitOfDiscreteSeriesNumeratorTranscriptionProof`). That theorem derives the target from
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement R`, the character formula of limits
of discrete series on the compact Cartan subgroup of the identity component of `⁰G`; it combines
the reduction `limitOfDiscreteSeriesCartanNumeratorRankOneReduction`, the transfer of regular
character functions to the identity component (`identityComponentRegularCharacterTransfer`), and
the transcription of the formula to the ρ-cover (`limitOfDiscreteSeriesNumeratorTranscription`).

The compact Cartan formula in split rank at most one is
`limitOfDiscreteSeriesCompactCartanCharacterRankOne` (module
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof`).

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
