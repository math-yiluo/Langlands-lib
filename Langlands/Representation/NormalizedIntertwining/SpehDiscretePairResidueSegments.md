# Segment blocks for the Speh–discrete residue

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.6.2, printed p. 620,
use the union and intersection of the two outer segments in the inducing data for the
residue. Write `k = a + 1`, let `ℓ` and `ℓ'` be the original segment lengths, and use the
common twist parameter `c = s₀ + k/2`. The union starts at `Δ.base[-k]` and has length
`max(ℓ, ℓ') + k`. When `k < min(ℓ, ℓ')`, the intersection starts at
`Δ.base[max(ℓ − ℓ', 0)]` and has length `min(ℓ, ℓ') − k`.

The degree proofs factor out the common cuspidal rank and add the segment lengths.
At `k = min(ℓ, ℓ')` the union alone has degree `Δ.degree + Δ'.degree`. In the overlap
case the intersection and union have that combined degree.

The two shape lemmas use the order prescribed by `IsSpehDiscretePairResidueImage`.
They put the intersection first when it exists, the union next, and the shorter Speh
block last. The segment heads have parameter `c` and the shorter Speh block has
parameter `c − a/2`. The existence lemma chooses the heads with
`Classification.segmentSpecialConstituentExistence`, uses the two degree identities
to verify the total size, and supplies the blocks at those parameters.
