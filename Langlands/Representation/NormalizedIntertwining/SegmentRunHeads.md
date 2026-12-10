# Multisegment parameters of the item images

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunHeads`.

Let the block `π i` be the irreducible head of the segment `Δ i`, of degree `n i + 1`. The image
of the reversal of an item `x = (i, lo, hi)` at its source offsets is the Langlands quotient of
the centred Speh induction of `π i` of length `hi + 1 − lo`. Its multisegment is therefore the sum
of the twists of `Δ i` by the source offsets (`itemImage_isLanglandsHead`). Hence the pair
denominators of the item images factor through those of the members
(`arr_hasRefinedPairPolynomials`), the input `HasRefinedPairPolynomials` of the exchange move.

## Declarations

- `sum_singleton_ofFn`: `∑ k, {f k} = List.ofFn f` as multisets.
- `sum_twist_itemSourceOffsets`: for a valid item, the twists of a segment by the source offsets
  form `Classification.spehSegmentMultisegment Δ (itemLen x)`, since the source offset
  `(hi − lo)/2 − r` is the centred exponent `(itemLen x − 1)/2 − r`.
- `itemLen_pos_of_le`: a valid item has a positive number of members.
- `itemImage_isLanglandsHead`: under `LanglandsQuotientImageStatement`, for irreducible
  admissible unitarizable square-integrable blocks with segment heads `Δ i`, the item image
  (`blockImage`) is a Langlands head of `∑_r {Δ i}[itemSourceOffsets r]`. Proof: take the Speh
  datum `d` of `π i` with length `itemLen x` (`Classification.SpehDatum`) and its segment product
  datum `d.segmentProductDatum (Δ i)`, which is precedence-ordered and has segment heads
  (`segmentProductDatum_isPrecedenceOrdered`, `segmentProductDatum_hasSegmentHeads`) and whose
  induced representation is `d.centeredInduced`. `LanglandsQuotientImageStatement` makes the range
  of the value of `Qi x` at the source offsets an irreducible head of the induced
  representation. This transports to `blockImage` (`IsIrreducibleHead.of_targetEquiv` with
  `nonempty_range_equiv_blockImage`) and to `twistedProductInduced` (`IsIrreducibleHead.of_equiv`
  with `yEquiv`), which is `d.centeredInduced` once the source offsets are rewritten as the centred
  exponents.
- `arr_hasRefinedPairPolynomials`: `HasRefinedPairPolynomials` for the item images of an
  arrangement, the reversed member blocks and the reversed source offsets. Proof:
  `hasRefinedPairPolynomials_of_exists_isLanglandsHead` (module `SubblockPairPolynomials`) with
  the singletons `{Δ i}` for the members (`Multisegment.isLanglandsHead_singleton_of_degree_eq`)
  and `itemImage_isLanglandsHead`, after reindexing the sum by the reversal.
