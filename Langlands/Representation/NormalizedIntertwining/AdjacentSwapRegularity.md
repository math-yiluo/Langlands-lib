# Adjacent transpositions of many blocks with surjective normalized value

Module `Langlands.Representation.NormalizedIntertwining.AdjacentSwapRegularity`.

The normalized operator of an adjacent transposition on many blocks, from the exchange of the
two blocks alone in both orders: a presentation regular at the point with surjective value. The
result holds for any block shape and any adjacent pair of positions; it is used for the exchange
moves of the argument over arrangements of segment runs (module `SegmentRunSwapFamilies`).

## Declarations

- `swapTwoBlocks`: the two blocks of a two-block datum in the other order;
  `permutedShape_twoBlocks_heq`, `permutedBlocks_twoBlocks_heq`: it is the exchanged datum.
- `exists_adjacentSwap_surjective`: let the blocks be irreducible and admissible. If the exchange
  of the blocks `j`, `j + 1` alone is holomorphic at their parameters, and so is the exchange of
  the two blocks in the other order at the exchanged parameters, then the adjacent transposition
  `Equiv.swap j (j + 1)` of the whole datum has a normalized presentation regular at `s` with
  surjective value. Proof: `adjacentSwap_isNormalizedHolomorphicAt` (module `AdjacentPairStages`)
  in both orders gives holomorphy of the transposition and of its inverse on the exchanged datum;
  then `normalizedValue_bijective_of_inverse_holomorphic` (module `SquareIntegrableHolomorphy`,
  with the cocycle relation `NormalizedCocycleStatement` as hypothesis) gives bijectivity of the
  value, of which the theorem returns surjectivity. The
  shapes are compared with `permutedShape_permutedShape` (module `PermutedDataTransport`).
- `exists_adjacentSwap_surjective_of_lt`: the same with the position `j` given with an explicit
  bound `j < D.length`.
