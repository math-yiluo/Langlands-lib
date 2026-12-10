# The item-level exchange operator

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapFamilies`.

The images of the item reversals are irreducible: they are Langlands quotient images
(`LanglandsQuotientImageStatement`, module `LanglandsQuotientImage`). The exchange of two
adjacent unlinked items of an arrangement has a presentation on the item images regular at the
item centres with surjective value (`exists_swapQ`).

## Declarations

- `itemImage_irreducible`: the image of the reversal of an item at its source offsets is
  irreducible and admissible. The source offsets decrease, so `LanglandsQuotientImageStatement`
  makes the range of the value an irreducible head of the induced representation; the range is
  equivalent to `blockImage` (`nonempty_range_equiv_blockImage`), and irreducible smooth
  representations are admissible.
- `itemImage_heq`: item images of equal items.
- `itemPairBlocks`: the two item images as blocks of a two-block shape.
- `itemImage_value`, `itemPair_value₀`, `itemPair_value₁`: each item image is equivalent to the
  range of a value of the reversal of `BlockShape.uniform (itemLen x) (n x.1 + 1)` at the
  exponents `(hi − lo)/2 − j`, the hypothesis of `UnlinkedSpehPairStatement` on Speh blocks.
- `itemPair_holomorphic`: MW §I.6.3 (ii) for two items that are not linked in
  `spehSegmentData`: the exchange of the two item images is holomorphic at the two centres, in
  both orders. Proof: `unlinkedSpehPair_holomorphic` with `k = hi − lo`, `k' = hi' − lo'`;
  linked Speh triples would be linked items (`spehSegmentData_linked`).
- `arrShape_size_item`, `localImage_item_heq`, `arrCentre_item`: the size, item image and centre
  at a position of an arrangement holding a given item.
- `localImage_irreducible`: every item image of an arrangement is irreducible and admissible.
- `exists_itemSwapQ`: for an arrangement whose items at the adjacent positions `j`, `j + 1` are
  unlinked items `x`, `y`, the transposition of these positions has a normalized presentation on
  the item images regular at the centres with surjective value. Proof:
  `exists_adjacentSwap_surjective_of_lt` (module `AdjacentSwapRegularity`) with the two-block
  inputs from `itemPair_holomorphic`.
- `swapPerm_eq`, `exists_presentation_of_perm_eq`: presentations transport along equal
  permutations.
- `exists_swapQ`: the same for `A = L ++ x :: y :: R` and the transposition `swapPerm L R x y`.
