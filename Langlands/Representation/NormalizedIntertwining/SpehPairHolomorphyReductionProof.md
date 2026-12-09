# Proof of the reduction of MW §I.6.3 (ii)

Module `Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReductionProof`.
The theorem `unlinkedSpehPairReduction` proves `UnlinkedSpehPairReductionStatement` (module
`SpehPairHolomorphyReduction`): `DiscretePairPoleStatement` (MW I.4 (i)),
`SpehPairDominationHolomorphyStatement` (MW I.6.3 (i)), `SpehPairRankOneHolomorphyStatement`
and `SpehPairIrreducibilityCriterionStatement` imply `UnlinkedSpehPairStatement` (MW I.6.3
(ii)). The argument is MW's proof of Lemma I.6.3 (ii), Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), printed pp. 622–624. Notation is that of
`SpehPairHolomorphy.md`: `t = (Δ.length − 1)/2`, `t' = (Δ'.length − 1)/2`,
`a = Re c − k/2`, `b = Re c + k/2`, `a' = Re c' − k'/2`, `b' = Re c' + k'/2`, and
`y = Im(c − c')`.

## Auxiliary results

- `isNormalizedHolomorphicAt_of_heq`: holomorphy of `N(σ, π, ·)` at `s` is transported along
  an equality `N₁ = N₂` of total ranks and heterogeneous equalities (`HEq`) of the shapes,
  permutations, blocks and points. The proof substitutes all the equalities.
- `blockShape_heq_of_size`: two block shapes of total ranks `N₁ = N₂` with equal lengths and
  equal sizes are `HEq` (by `BlockShape.ext_of_size` after substituting the ranks).
  `twoBlocks_heq_permutedShape` applies it to `Shahidi.twoBlocks m' m` and
  `permutedShape (Shahidi.twoBlocks m m') (Equiv.swap 0 1)`, whose total ranks are `m' + m`
  and `m + m'`.
- `twist_iso_symm`: condition (1) is symmetric. If the ranks `d = d'` agree and
  `A' ⊗ |det|^{−iy} ≅ A`, then `A ⊗ |det|^{iy} ≅ A'`. The isomorphism is the composite of
  the twist by `|det|^{iy}` of the given one (`SmoothRep.twistIso`), the composition of
  twists (`SmoothRep.twistTwistIso`), the identity `|det|^{iy} |det|^{−iy} = 1` (from
  `determinantComplexPower_neg`) and the twist by the trivial character
  (`SmoothRep.twistOneIso`).
- `exists_twist_iso_of_eq`: condition (1) depends on the real number `y` only through its
  value. This lets the proof replace `Im s₀` in `DiscretePairPoleStatement` by `Im(c − c')`
  without rewriting inside the proof terms of the twists.

## `spehPair_holomorphicAt_of_not_linked_right`

With the data of `UnlinkedSpehPairStatement`, assume that conditions (1), (2) and (3)(ii)
do not all hold. Then `N(σ, J, ·)` is holomorphic at `s`.

- If `b' − |t − t'| ≤ b` or `a' − |t − t'| ≤ a`, this is
  `SpehPairDominationHolomorphyStatement`.
- Otherwise `b < b' − |t − t'|` and `a < a' − |t − t'|`. Let `π = (δ, δ')` be the blocks on
  `Shahidi.twoBlocks n n'` (`Fin.cases`). By `SpehPairRankOneHolomorphyStatement` it is enough
  that `N(σ, π, ·)` is holomorphic at `(c + x, c' + x')` for `x = k/2 − j`, `x' = k'/2 − j'`,
  `j ≤ k`, `j' ≤ k'`. By `DiscretePairPoleStatement` (first part) it is enough that the pole
  condition `P` fails there. Suppose it holds, with `s₀ = c + x − c' − x'`. Then
  `Im s₀ = y`, so (a) gives condition (1) (`exists_twist_iso_of_eq`). From
  `Re s₀ − (t + t') = z ∈ ℤ` one gets
  `a − a' − (t − t') = z + Δ'.length − 1 − k + j + k' − j'`, which is condition (2). From
  `−(1 + t + t') ≤ Re s₀`, `j ≥ 0` and `j' ≤ k'` one gets `a' − b ≤ 1 + t + t'`. Together
  with the two strict inequalities this is (3)(ii), a contradiction. The arithmetic is done
  by `linarith`.

## `unlinkedSpehPairReduction`

Assume the triples are not linked.

- *Holomorphy of `N(σ, J, ·)` at `s`.* Not linked implies that (1), (2), (3)(ii) do not all
  hold, so `spehPair_holomorphicAt_of_not_linked_right` applies.
- *Holomorphy of `N(σ, σJ, ·)` at `σs`.* Apply `spehPair_holomorphicAt_of_not_linked_right`
  to the exchanged data `(δ', δ)`, `(Δ', ρ')`, `(Δ, ρ)`, `(k', k)`, the blocks
  `Jsw = (J 1, J 0)` on `Shahidi.twoBlocks ((k' + 1)n') ((k + 1)n)` and the point
  `(c', c)`. The hypotheses on `Jsw 0` and `Jsw 1` are those on `J 1` and `J 0`. If (1),
  (2), (3)(ii) held for the exchanged data, the original triples would be linked:
  `twist_iso_symm` turns the exchanged (1) into (1), `−z` witnesses (2), and the exchanged
  (3)(ii) is (3)(i) (using `|t' − t| = |t − t'|`). The result is transported to the shape
  `permutedShape S σ`, blocks `permutedBlocks σ J` and point `permutedParameter σ s` by
  `isNormalizedHolomorphicAt_of_heq` and `twoBlocks_heq_permutedShape`; the blocks and points
  agree coordinatewise by `rfl`.
- *Irreducibility of `I(J, s)`.* `SpehPairIrreducibilityCriterionStatement` applied to the two
  holomorphy results.

The core lemma and the final theorem elaborate long statements and need
`maxHeartbeats 1000000`.
