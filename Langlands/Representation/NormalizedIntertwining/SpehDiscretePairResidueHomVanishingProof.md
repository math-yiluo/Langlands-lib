# Proof of MW I.6.2 (5): no maps from `J(δ, -a-1, 0) × δ''` to `d × d' × J(δ, -a, 0)`

Source: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.6.2, proof of (i), assertion (5), printed pp. 620–621.

The module proves
`spehDiscretePairResidueHomVanishing : SpehDiscretePairResidueHomVanishingStatement`
(statement in the module `SpehDiscretePairResidueInputs`). With the data of
`SpehDiscretePairResidueStatement`, `k = a + 1 ≤ min(ℓ, ℓ')`, a point `s` with
`IsSpehDiscretePairPoint … k s`, and a target `I(K, u)` described by
`IsSpehDiscretePairResidueImage`, every intertwining map `I((J, J'), s) → I(K, u)` vanishes.

## Route

MW prove (5) by looking at the cuspidal end `ρ[-t-a-1]` of the target, which does not occur at
the corresponding end of the source. The implemented proof follows this idea. Write
`t = (ℓ - 1)/2`, `c₀ = (Δ.twist t).base` (represented by the unitarizable `ρ`),
`c = s₀ + (a + 1)/2`, and `Δu` for the union segment of `IsSpehDiscretePairResidueImage`
(beginning `Δ.base.twist (-(a+1))`, length `max ℓ ℓ' + a + 1`). The cuspidal datum is
`κ = (ν^c Δu).base`. It equals `ν^w c₀` with `w = s₀ - (a+1)/2 - t` (rewriting
`Δ.base = c₀.twist (-t)`, `base_eq_twist_neg`). `A'` is the smooth dual (`dualRep`) of a
representative of `κ`, so it represents `dualDatum κ`. The argument has three steps, all
through the inverse-transpose pullback `θ`.

1. **Source.** `θ(I((J, J'), s))` is the binary product `θ(J'[s₁]) × θ(J[s₀])`, up to rank
   transport (`castIso_product_two`, `castIso_itPullback_binary`). Both factors are left
   `A'`-reduced and have finite length, by `IsSpehBlock.itPullback_twist_leftReduced` (module
   `SpehBlockRightEnds`).
   * For `J`, a Speh block for `(δ, a + 1)`, the condition is
     `Re w < Re s₀ - t + (a+1)/2`, true since `a + 1 > 0`.
   * For `J'`, a Speh block for `(δ', 0)`, the condition is `Re w < Re s₁ - t'`. By the
     pair-point condition, `Re s₁ = Re s₀ + (a+1)/2 + |t - t'|`, and `|t - t'| ≥ t' - t`.
   The product clause of `leftCuspidalDerivativeLemma` makes the product left `A'`-reduced, and
   `binaryProduct_hasFiniteLength` gives finite length. `leftReduced_of_castIso` and
   `hasFiniteLength_of_castIso` transport both to `θ(I((J, J'), s))`.
2. **Target.** In both cases of `IsSpehDiscretePairResidueImage` (two blocks `d' × S` when
   `min ℓ ℓ' = a + 1`, three blocks `d × d' × S` otherwise), `I(K, u)` is the binary product of
   its twisted blocks up to rank transport (`castIso_product_two`, `castIso_product_three`,
   `castIso_twist_cast'`). The twisted block `d'[c]` is the head of `ν^c Δu`
   (`isSegmentHead_complexTwistSegment`), and the Speh factor is `S[c - a/2]`. By
   `hasLeftEnd_itPullback_pair` (module `SpehDiscretePairResidueTarget`), `θ(d'[c] × S[c - a/2])`
   has `A'` as a left end. In the three-block case,
   `θ(d[c] × (d'[c] × S[c - a/2])) ≅ θ(d'[c] × S[c - a/2]) × θ(d[c])` (`castIso_itPullback_binary`),
   and `HasLeftEnd.binary` keeps the left end. So `θ(I(K, u))` embeds into `A' × σ` for some `σ`.
3. **Vanishing.** `LeftReducedHomVanishing.eq_zero_of_leftReduced_itPullback` (module
   `LeftReducedHomVanishing`) concludes that every intertwining map
   `I((J, J'), s) → I(K, u)` is zero. A nonzero map would give an irreducible subquotient of the
   source whose inverse transpose embeds into `A' × σ`, which left reducedness forbids.

The proof uses none of the statements `SpehDiscretePairHolomorphyStatement`,
`SpehDiscretePairResidueStatement`, `UnlinkedSpehPairStatement`,
`SpehPairDominationHolomorphyStatement`, `SquareIntegrableSegmentDiagramStatement`,
`GenericSegmentDiagramStatement`, `GenericSegmentImageStatement`,
`SpehBlockHolomorphyStatement` or `UnitaryHolomorphyStatement`.

## Auxiliary statements in this module

* `leftReduced_of_castIso`, `hasFiniteLength_of_castIso`: left reducedness and finite length
  are invariant under isomorphism up to rank transport (`CastIso`).
