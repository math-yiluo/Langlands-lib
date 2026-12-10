# The reversed product of twisted blocks as an opposite induction

Module `Langlands.Representation.NormalizedIntertwining.QuotientImageOpposite`.

## Declarations

- `QuotientImage.reversed_grouping` compares two groupings. Let `q : Fin r → Fin m` and
  `q' : Fin r → Fin m'` be surjective, `u` strictly decreasing on `Fin m`, `b` strictly
  decreasing on `Fin m'`, and `w` a permutation of `Fin r` with `b (q' i) = -u (q (w i))`.
  Then `m' = m` and `q (w i) = rev (q' i)` after casting `q' i` along `m' = m`. The maps
  `j ↦ -u (rev j)` and `b` are strictly decreasing with the same range, so their domains
  have equal cardinality and the maps agree after transport
  (`StrictAnti.range_inj_of_wellFoundedGT`).
- `QuotientImage.nonempty_productInduced_iso` shows that normalized products whose blocks agree
  along an order isomorphism of the block indices, up to rank transport (`RankIso`), are
  isomorphic.
- `Classification.A6ii.commonExponentIso` supplies the common-twist isomorphism used here. It shows that in positive rank, a product of blocks is
  isomorphic to the twist by `ν^s` of the product of the blocks twisted by `ν^{-s}`
  (`twistedProductCharacterTwist`).
- `QuotientImage.segmentFactor_cast` shows that real twists commute with rank transport.
- `QuotientImage.rankIso_productInduced_segmentFactor` applies in positive rank. If the
  factors `Z_k` twisted by `ν^{-c}` match irreducible, unitarizable square-integrable
  factors `σ_k` along a bijection, and the product of the `σ_k` is isomorphic to `τ`,
  then the product of the `Z_k` is
  rank-isomorphic to `ν^c τ` (`rankIso_productInduced_iff` with `temperedBlockUniqueness`).
- `QuotientImage.nonempty_reversedProduct_iso_opposite` shows that for Langlands data `t` in tempered
  form, the upper product of its twisted blocks in the reversed order is isomorphic to
  `opposite T t.shape (twistedTensor T t)` (`glOppositeProductReversal`).
- `QuotientImage.rankIso_of_heq` shows that heterogeneously equal representations of general linear
  groups of equal rank are rank-isomorphic.
- `QuotientImage.nonempty_reversed_iso_opposite`. Let `δ`, `s` be as in
  `squareIntegrableDatum`, and let `t`, `q`, `C`, `ec`, `σC` be a grouping of the twisted
  blocks into Langlands data in tempered form. The grouping has `q` surjective with
  `Re(s_i) = t.exponent (q i)`, the fibre of `j` enumerated by the blocks of `C j`, and the
  product over `C j` of factors `σC j k`, each rank-isomorphic to the unitary part
  `ν^{-Re(s_i)}(δ_i ⊗ |det|^{s_i})` of the corresponding block, isomorphic to
  `t.blocks j`. Given square-integrability of these unitary parts, `I(wδ, ws)` for
  `w = Fin.revPerm` is isomorphic to
  `opposite T t.shape (twistedTensor T t)`.

## Proof of `nonempty_reversed_iso_opposite`

The blocks of `I(wδ, ws)` are the twisted blocks in the reversed order, with weakly
increasing real exponents. `orderedExponentGrouping` applied to the negated exponents
groups them into maximal runs of equal real part, with a coarse shape `D'`, and
`Parabolic.orderedProductRegrouping` identifies `I(wδ, ws)` with the product over `D'` of
the products of the runs. By `reversed_grouping`, `D'` has as many blocks as `t.shape` and
the run of index `j'` consists of the blocks of the group `rev j'` of `t`, in the reversed
order. Each run has the common exponent `c = t.exponent (rev j')` and its product is
rank-isomorphic to `ν^c t.blocks (rev j')` by `rankIso_productInduced_segmentFactor`, with
the bijection from the run to the factors of `C (rev j')` given by `w`. The rank transports
produced by the regrouping are handled by `rankIso_of_heq`. `nonempty_productInduced_iso`
along the order isomorphism `Fin.castOrderIso` then identifies the regrouped product with
the upper product over `t.shape.reverse` of the reversed twisted blocks, and
`nonempty_reversedProduct_iso_opposite` with the opposite induction.

## Provenance

The reversed product and regrouping by equal real parts follow Mœglin–Waldspurger (1989),
§I.1 (printed p. 608) and §I.2 (1). The reversal of block products uses
`GLOppositeProductReversalStatement`.
