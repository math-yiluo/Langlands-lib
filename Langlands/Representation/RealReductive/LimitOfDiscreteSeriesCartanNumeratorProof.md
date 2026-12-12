# The signed ρ-cover numerator of a limit of discrete series

Lean module: `Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorProof`.

This module proves `Langlands.RealReductive.LimitOfDiscreteSeriesCartanNumeratorStatement`
(module `DiscreteSeriesCartanCharacterReductionStatement`) for every `R`, as
`Langlands.RealReductive.limitOfDiscreteSeriesCartanNumerator`, at the statement's universe
parameters `u`, `v`, `w`, with no added hypothesis.

## Statement

`LimitOfDiscreteSeriesCartanNumeratorStatement R` is part (a″) of design-note item S14.5. For a
limit of discrete series of compact Cartan data on `⁰G` and an elliptic θ-stable Cartan
subalgebra `𝔥` of `G`, the regular character times the Weyl denominator on the ρ-cover of the
Cartan subgroup of `𝔥` is the signed alternating sum over the Weyl group (Knapp, *Representation
Theory of Semisimple Groups*, 1986, proof of Theorem 12.26 (a), printed pp. 460–466).

## Proof

The proof applies `limitOfDiscreteSeriesCartanNumerator_of_compactCartanCharacter` (module
`LimitOfDiscreteSeriesNumeratorTranscriptionProof`). That theorem derives the target from
`LimitOfDiscreteSeriesCompactCartanCharacterStatement` for the identity component of `⁰G`
(whenever `R` has connected real points); it combines the reduction
`limitOfDiscreteSeriesCartanNumeratorReduction`, the transfer of regular character functions to
the identity component (`identityComponentRegularCharacterTransfer`), and the transcription of the
formula to the ρ-cover (`limitOfDiscreteSeriesNumeratorTranscription`).

The required instance of `LimitOfDiscreteSeriesCompactCartanCharacterStatement` is supplied by
`RealReductiveGroup.IsLimitOfDiscreteSeries.compactCartanCharacter` (module
`LimitOfDiscreteSeriesCompactCartanCharacterRankOneProof`). That theorem gives the compact Cartan
character formula for a limit of discrete series of any real reductive group whose underlying
topological group is connected (a `ConnectedSpace` instance), from
Harish-Chandra's formula for the discrete series of regular parameter `λ + μ` and the effect of
the tensoring functor on the character (Knapp 1986, Theorem 12.7 (a) and Proposition 10.44 (b)).
The proof introduces the data of the statement, records the connectedness of the group and the
Haar property of the measure as instances, and applies that theorem. No hypothesis on the split
rank enters.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
