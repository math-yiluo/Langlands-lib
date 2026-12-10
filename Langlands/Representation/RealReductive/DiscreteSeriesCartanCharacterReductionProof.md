# The five parts of the characters of discrete series on a compact Cartan subgroup imply it

`Langlands.RealReductive.discreteSeriesCartanCharacterReduction R` proves
`DiscreteSeriesCartanCharacterReductionStatement R` (module
`DiscreteSeriesCartanCharacterReductionStatement`), for every linear real reductive group `R`
and at the universes `u`, `v`, `w`: the parts

- `DiscreteSeriesCartanExpansionStatement R` (a),
- `DiscreteSeriesCartanParameterNumeratorStatement R` (a′),
- `LimitOfDiscreteSeriesCartanNumeratorStatement R` (a″),
- `DiscreteSeriesCartanVanishingStatement R` (the first half of (b)),
- `DiscreteSeriesCartanOccurrenceStatement R` (the second half of (b))

imply `DiscreteSeriesCartanCharacterStatement R`, the statement S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).

## Proof

Each part consists of the hypotheses of `DiscreteSeriesCartanCharacterStatement` (connected real
points `hconn`, the derived inner type `hR` and structure `R₀` on `⁰G`, a θ-stable Cartan
subalgebra `𝔥` of split rank `0`, a positive system `P`, a Haar measure `μ` on `⁰G`) followed by
one of its five conjuncts. The proof introduces the five parts and these hypotheses, applies each
part to `hconn`, `𝔥`, `P`, `μ` and the hypotheses on them, and combines the five results with the
anonymous constructor of the conjunction. The `let` bindings of `hR` and `R₀` unfold by
definition, so each part, applied this way, has the type of the corresponding conjunct, including
the three parts that do not bind `R₀`.

The proof uses nothing beyond the definitions; it proves none of the parts.
