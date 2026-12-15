# Reduction of MW §I.6.3 (i) to its steps

In `Langlands.Representation.NormalizedIntertwining.SpehPairDominationReduction`,
`spehPairDominationHolomorphy_of` shows that six propositions together imply
`SpehPairDominationHolomorphyStatement` (module `SpehPairHolomorphy`), Lemma I.6.3 (i) of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989)
(`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603), for a
\(p\)-adic field. The proof follows MW's proof of the Lemma, printed pp. 622–624.

The six hypotheses of `spehPairDominationHolomorphy_of` are

- `hA : SpehPairRankOneHolomorphyStatement` (module `SpehPairHolomorphyReduction`) gives
  the rank-one step. If the operators `N(σ, (δ, δ'), ·)` are holomorphic at the points
  `(c + k/2 − j, c' + k'/2 − j')`, `j ≤ k`, `j' ≤ k'`, then `N(σ, (J, J'), ·)` is
  holomorphic at `(c, c')`.
- `hB : DiscretePairPoleStatement` (module `DiscretePairPoles`) describes the poles of
  `N(σ, (δ, δ'), ·)` as in MW §I.4 (i).
- `hC : SpehBlockLeftSplitStatement`, `hD : SpehBlockRightSplitStatement`,
  `hE : SpehDiscretePairHolomorphyStatement` (MW §I.6.2, Lemma (i)) and
  `hF : SpehPairAdjointHolomorphyStatement` (the compact Hermitian form of MW §I.1 (4)), all from the module
  `SpehPairDominationInputs`.

## Notation

As in `SpehPairHolomorphy` and `SpehPairDominationInputs`, `δ`, `δ'` are irreducible
unitarizable square-integrable representations of `GL_n(F)`, `GL_{n'}(F)` with parameters
`(ρ, t)`, `(ρ', t')`. Let `J` be a pair of Speh blocks for `(δ, k)` and `(δ', k')`.
For `s = (c, c')`, set `a = Re c − k/2`, `b = Re c + k/2`, `a' = Re c' − k'/2`,
`b' = Re c' + k'/2` and `σ = Equiv.swap 0 1`. If `b' − |t − t'| ≤ b` or
`a' − |t − t'| ≤ a`, then `N(σ, J, ·)` is holomorphic at `s`.

## Auxiliary declarations

- `pairBlocks hm hm' V W` from `SpehBlockSplitAssembly` forms the blocks `(V, W)` on `Shahidi.twoBlocks m m'`.
- `exists_int_halfLength_add_abs` shows that for `t = (L − 1)/2`, `t' = (L' − 1)/2` with `L, L' ∈ ℕ`,
  `t + t' + |t − t'| = 2 max(t, t')` is an integer.
- `isSpehBlock_zero_of_exists`, `exists_of_isSpehBlock_zero`, `isSpehBlock_one_of_exists`,
  `exists_of_isSpehBlock_one` convert between the hypotheses on `J 0` and `J 1` in
  `SpehPairDominationHolomorphyStatement` and `SpehPairRankOneHolomorphyStatement` and
  the predicates `IsSpehBlock … (J 0)` and `IsSpehBlock … (J 1)`. Each lemma uses `exact`.
- For segment parameters `P`, `P'` (`Classification.SquareIntegrableSegmentParameter`)
  of `δ`, `δ'`, `SegmentBaseTwist P P' y` expresses the condition
  `ρ ⊗ |det|^{iy} ≅ ρ'` (the sign-corrected condition (a) of MW §I.4, explained in the Markdown
  of `DiscretePairPoles`), in the form used by
  `DiscretePairPoleStatement` and `SpehDiscretePairHolomorphyStatement`. The proofs pack the
  parameters `(Δ, ρ, …)` of the target into such records.

## Proof

**Rank-one case (`holomorphic_of_rankOne`, MW p. 622).** Suppose condition (a)
fails at `y = Im(c − c')`, `b − b' − (t + t')` is not an integer, or `b' − |t − t'| ≤ a`.
By `hA` it suffices that `N(σ, (δ, δ'), ·)` is holomorphic at
`(c + k/2 − j, c' + k'/2 − j')` for `j ≤ k`, `j' ≤ k'`. The difference of these coordinates
has imaginary part `y` and real part `(b − j) − (b' − j') ≥ a − b'`. By `hB` a pole needs
(a) at `y`, `(b − j) − (b' − j') − (t + t') ∈ ℤ` and `(b − j) − (b' − j') < −|t − t'|`.
The first fails in the first case, the second in the second (as `j, j'` are integers) and the
third in the third (as `a − b' ≥ −|t − t'|`).

**Case `k' = 0` of `b' − |t − t'| ≤ b` (`holomorphic_of_dominated_zero`, MW pp. 622–623).**
Here `a' = b' = Re c'`. Outside the rank-one case, (a) holds, `b − b' − (t + t') ∈ ℤ` and
`a < c₀ := b' − |t − t'|`. By `exists_int_halfLength_add_abs`, `b − c₀` is a natural number,
and `b − c₀ < b − a = k`.

- If `b − c₀ = 0`, then `b' = b + |t − t'|` and `hE` gives holomorphy.
- If `b − c₀ = m + 1`, write `k = k₁ + m + 1` and apply `hC` with `k₂ = m`. The first piece
  `J(δ, a, c₀)` at `(c − (m + 1)/2, c')` has right end `c₀`, so `hE` applies to it (the
  imaginary part of the difference is still `y`). The second piece `J(δ, c₀ + 1, b)` at
  `(c + (k₁ + 1)/2, c')` has left end `c₀ + 1 ≥ b' − |t − t'|`, so the rank-one case
  applies.

**Case `b' − |t − t'| ≤ b` (`holomorphic_of_dominated`, MW p. 623).** Induction on `k'`,
for all `k`, `J`, `s`. For `k' = 0` this is the previous case. For `k' + 1`, `hD` splits
`J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')`. The first pair, at `(c, c' − (k' + 1)/2)`, has
second block `δ'[a']` with `a' ≤ b'`, so the case `k' = 0` applies. The second pair, at
`(c, c' + 1/2)`, has second block `J(δ', a' + 1, b')` with the same `b'`, so the induction
hypothesis applies.

**Main theorem (`spehPairDominationHolomorphy_of`, MW p. 624).** If `b' − |t − t'| ≤ b`,
apply `holomorphic_of_dominated`. If `a' − |t − t'| ≤ a`, apply `holomorphic_of_dominated`
to `δ'`, `δ` and the swapped pair `pairBlocks … (J 1) (J 0)` at `(−c̄', −c̄)`. Its ends are
`b_new = −a'` and `b'_new = −a`, so its hypothesis `b'_new − |t − t'| ≤ b_new` is
`a' − |t − t'| ≤ a`. Then `hF` transfers holomorphy back to `J` at `s`.

## Lean remarks

`holomorphic_of_rankOne` and `spehPairDominationHolomorphy_of` are compiled with
`set_option maxHeartbeats 800000` because unifying the hypothesis on `J 1` with `IsSpehBlock` and
with the binders of `SpehPairRankOneHolomorphyStatement` makes the elaborator check slow
definitional equalities. The condition (a) at a shifted point is transported to the original
point by a lemma generalizing over `y` (`SegmentBaseTwist P P' y` for `y = Im(c − c')`),
because the imaginary part occurs inside a dependent twist that `rw` cannot rewrite.
