# The Speh-block embedding for two blocks

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3,
printed p. 623: a Speh block `J(δ, a, b)` for `(δ, k)`, `k = k₁ + k₂ + 1`, embeds into
`J(δ, a, a + k₁) × J(δ, a + k₁ + 1, b)`. This module transports
`exists_spehSegment_embedding`, stated on the segment shapes, to the uniform shape of
`IsSpehBlock` and to the two-block shape `twoBlocks ((k₁ + 1) n) ((k₂ + 1) n)`.

## Transport lemmas

All are proved by substituting the equalities of ranks and lengths and then the
heterogeneous equalities.

- `exists_normalizedValue_range_congr` and its hypothesis-first form
  `exists_normalizedValue_range_of_heq`: being isomorphic to the image of a normalized value
  is unchanged under an equality of ranks and heterogeneous equalities of the shape, the
  blocks, the parameter, the permutation and the representation.
- `exists_injective_induced_congr` and `exists_injective_induced_of_heq`: an injection of a
  representation into `I(π, s)` is transported in the same way.
- `isSpehBlock_of_heq`: `IsSpehBlock δ k V` is unchanged under an equality `k = k'` and a
  heterogeneous equality of `V`.
- `exists_heq_smoothRep` and `exists_heq_blocks`: a smooth representation of `GL_N`, or a block
  family, has a heterogeneously equal copy over every equal rank, or every heterogeneously
  equal shape.
- `heq_apply_of_heq_blocks`: the blocks of heterogeneously equal block families are
  heterogeneously equal.
- `heq_fun_fin` and `heq_revPerm`: functions of the index, and the order-reversing
  permutations, of `Fin L` and `Fin L'` with `L = L'` agree heterogeneously.

## The embedding

`exists_spehBlock_split_embedding`: let `δ` be an irreducible unitarizable
square-integrable representation of `GL_{n₀+1}(F)`, let `V` satisfy
`IsSpehBlock δ (k₁ + k₂ + 1) V`, and let `V'` be `V` viewed as a representation of
`GL_{(k₁+1)(n₀+1) + (k₂+1)(n₀+1)}(F)` (a heterogeneous equality). Then there are blocks
`ρ` on `twoBlocks ((k₁ + 1)(n₀ + 1)) ((k₂ + 1)(n₀ + 1))` with `IsSpehBlock δ k₁ (ρ 0)` and
`IsSpehBlock δ k₂ (ρ 1)`, and an injective intertwining map
`V' → I(ρ, spehSplitShift k₁ k₂)`.

Proof. The uniform shape of `k₁ + k₂ + 2` blocks of size `n₀ + 1` and the segment shape of
the two segments of lengths `k₁ + 1` and `k₂ + 1` have the same blocks, so the defining
normalized value of `IsSpehBlock` is transported to the segment shape (the constant blocks,
the centered exponents and the order-reversing permutation agree heterogeneously).
`exists_spehSegment_embedding` gives Speh blocks `J` on the two-block segment shape and the
embedding; `exists_heq_blocks` moves `J` to `twoBlocks`, `isSpehBlock_of_heq` moves the Speh
conditions, and `exists_injective_induced_of_heq` moves the embedding.
