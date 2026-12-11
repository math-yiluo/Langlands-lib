# The cuspidal left end of the inverse transpose of `d × d' × J(δ, -a, 0)`

This module is the target half of the argument of Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, §I.6.2, assertion (5), printed pp. 620–621. The representation
`d × d' × J(δ, -a, 0)` of `IsSpehDiscretePairResidueImage` embeds into a product whose last
factor is the cuspidal beginning of the union segment `Δu`, twisted by `c`. Equivalently, after
the inverse-transpose pullback `θ = hermitianItPullback`, its dual is a left end.

## Left ends

`HasLeftEnd T A X`: `X` embeds, up to rank transport (`Embeds`), into `A × W` for some `W` of
positive rank.

* `HasLeftEnd.of_embeds`: left ends pass to representations that embed.
* `HasLeftEnd.binary`: a left end of `X` is a left end of `X × Y` (associativity,
  `castIso_assoc`).

## Segment heads

* `hasLeftEnd_itPullback_of_isSegmentHead`: let `Z` be the head of a segment `Γ` of length at
  least two whose beginning is represented by `A`. Then `θZ` has `dualRep A` as a left end.
  Proof: `Z` embeds into the decreasing induced representation `ν^(m-1)A × ⋯ × A`
  (`IsSegmentHead.decreasingSocleEmbedding`). Its inverse transpose is the product of the
  pullbacks in the reversed order (`hermitianItPullbackProductIso`), with first block `θA`.
  Splitting off this block (`castIso_product_head`) and identifying `θA` with `dualRep A`
  (`nonempty_itPullback_iso_dualRep`) gives the left end.
* `commutes_twist_of_isSegmentHead`: a segment head `Z` of `Γ` commutes with the twist
  `δ[x]` of a segment head `δ` of `Δ` when `Γ` and `ν^x Δ` are not linked (`castIso_head_swap`,
  module `MoeglinWaldspurgerHeadMoves`).
* `not_isLinked_of_support_subset`: segments one of which contains the other are not linked.
* `complexTwistSegment_support_subset`: suppose `Δu` begins at the beginning of `Δ` twisted by
  `ν^(-(a+1))` and is longer than `Δ.length + a`. Then for `j ≤ a` the segment `ν^(c-j) Δ` is
  contained in `ν^c Δu`. Member `m` of `ν^(c-j) Δ` is member `m + (a - j) + 1` of `ν^c Δu`.

## The Speh factor

* `spehRowParameter`: the parameters `a/2 - (a - i) + z` of the reversed induction containing
  `J(δ, -a/2, a/2)[z]`.
* `IsSpehBlock.embeds_twist`: a Speh block for `(δ, a)` twisted by `|det|^z` embeds into the
  normalized induction of the rows `δ[spehRowParameter a n hn z i]` in increasing order. The
  block is the image of the normalized longest operator, so it embeds into the target of that
  operator (`exists_imageFactorization`). A common twist of all parameters is the ambient
  twist (`inducedCenterShiftEquiv`).
* `hasLeftEnd_itPullback_pair`: let `S` be a Speh block for `(δ, a)` and `Z` the head of
  `ν^c Δu`, for `Δu` as above. Then `θ(Z × S[c - a/2])` has the dual of the beginning of
  `ν^c Δu` as a left end. The rows of `S[c - a/2]` are `ν^(c - j) Δ`, `0 ≤ j ≤ a`, all
  contained in `ν^c Δu`. So `Z` commutes with each row and with their product
  (`Commutes.product`), and `Z × S[c - a/2]` embeds into `(rows) × Z`. Its inverse transpose is
  `θZ × θ(rows)` (`castIso_itPullback_binary`), and `θZ` has the required left end.
