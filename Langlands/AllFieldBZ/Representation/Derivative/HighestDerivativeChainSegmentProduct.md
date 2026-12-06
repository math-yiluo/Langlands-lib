# Derivative chains of subobjects of ordered segment products over local fields

These are derived proof lemmas for the irreducibility assertion in Zelevinsky (1980),
Theorem 8.1, over an arbitrary nonarchimedean local field. The inputs are actual product
data `c : SegmentProductDatum T n` with segment socles (`c.HasSegmentSocles`) and the
order condition that no earlier segment precedes a later one (`c.IsPrecedenceOrdered`).
Write `a = c.multisegment` and `k` for the sum of the ranks of the cuspidal bases of its
segments. The chains in the induction lemmas are `levelSequence a` from
`HighestDerivativeChain`. The first three results follow the p-adic module
`Langlands.Representation.Derivative.HighestDerivativeChainSegmentProduct`; the fourth,
`levelSequence_eq_of_chains`, has no p-adic counterpart.

## Rank bookkeeping

`multisegment_map_rank_sum` writes the total rank of `a` as `∑ i, rank (c.segments i)`.
`pos_of_multisegment_ne_zero` and `eq_zero_of_multisegment_eq_zero` say that a nonempty
multisegment lives on a group of positive rank and an empty one on `GL_0`, since the
segment degrees sum to `n`.

## One step

For nonempty `a`, `segmentProduct_step` gives `0 < k ≤ n`, ordered product data `c'` on
`GL_(n-k)` with segment socles and multisegment `a.filterMap SegmentContentShift.lower`,
and an isomorphism from the order-`k` derivative of `c.induced` to `c'.induced`. It also
gives vanishing of all higher feasible derivatives of `c.induced`, and nonvanishing at
order `k` for every nonzero smooth subrepresentation of `c.induced`.

The proof uses the published product derivative calculation
`segmentSocleProductHighestDerivative` (§6.6), preservation of the precedence order
under truncation (`precedenceOrderedList_filterMap_lower`, with
`cuspidalIntegralTwistFreeness`), and the homogeneity theorem
`segmentSocleProductHomogeneity` (Theorem 6.2), whose endpoint hypothesis follows from
the order condition (`precedenceOrdered_endpointSeparated`). For the last assertion, the
mirabolic restriction of the product has level `k` by the derivative calculation and
`segmentSocleProduct_nontrivial`. The restriction of a nonzero subrepresentation embeds
in it, so homogeneity gives it the same level, hence a nonzero order-`k` derivative.

## Quotients and pairings

- `not_derivativeChain_of_quotient`: for a short exact sequence `K → V → W` with `K`
  nonzero and `V` embedded in `c.induced`, the chain of `W` fails. If `a` is empty, `c`
  has rank zero and its product has dimension one
  (`SegmentProductOrderedAssembly.finrank_zeroDatum`). A nonzero `K` then fills `V`, and
  `W` is zero. Otherwise the first order in the chain is `k`. Exactness
  (`generalLinearDerivativeExactness`) gives a short exact sequence of derivatives, the
  order-`k` derivative of `K` is nonzero by the one-step lemma, and the derivative of `V`
  embeds in the truncated product. The induction hypothesis at the smaller rank handles
  the remaining orders.
- `derivativeChain_of_pairing`: if a nonzero `A` embeds in `c.induced` and has an
  invariant bilinear pairing with `B` nondegenerate in `A`, then the chain of `B` holds.
  For the empty chain, the pairing forces `B` to be nonzero. Otherwise `A` has highest
  order `k` by the one-step lemma and exactness. Twisting `B` by `|det|` (the character
  `ProductDualTwist.absCharacter` composed with the determinant) gives the pairing the
  covariance `|det|` on restriction to the mirabolic subgroup. The highest-derivative
  pairing theorem `mirabolicHighestDerivativePairing` then gives an invariant pairing at
  order `k`, nondegenerate in the derivative of `A`. This derivative is nonzero and
  embeds in the truncated product. Induction on rank, with determinant-twist invariance
  of the chain, returns to the original `B`.

## Comparing two products

`levelSequence_eq_of_chains`: let `c` and `d` be two such data on `GL_n`, let `A` embed
in `c.induced` and `B` in `d.induced`. If `A` has the chain along `levelSequence` of `d`
and `B` has the chain along `levelSequence` of `c`, then the two level sequences are
equal. If one multisegment is empty then `n = 0`, so both are empty. Otherwise compare
the heads, the total ranks `k_c` and `k_d`. If `k_c < k_d`, the order-`k_d` derivative of
`c.induced` vanishes, hence so does that of its subrepresentation `A` by exactness. This
contradicts `nontrivial_of_derivativeChain` for the rest of the chain of `A`. By
symmetry `k_c = k_d`. The order-`k` derivatives of `A` and `B` embed in the truncated
products and carry the tail chains. Induction on the rank gives equality of the tails.

## Sources

The last pairing step uses the published `mirabolicHighestDerivativePairing`, which
formalizes Bernstein–Zelevinsky, *Induced representations of reductive p-adic groups I*
(1977), Proposition 3.8 (`bernstein-zelevinsky-1977-induced-i`). The product and
homogeneity inputs are from A. V. Zelevinsky, *Induced representations of reductive
p-adic groups II* (1980), Theorem 6.2 and §6.6 (`zelevinsky-1980-induced-ii`). The chain
lemmas and the comparison of two products are auxiliary inductions proved here, not
statements attributed to those sources.
