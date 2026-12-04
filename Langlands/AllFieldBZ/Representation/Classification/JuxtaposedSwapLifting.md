# Adjacent swaps in a uniform normalized product

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
results of `Langlands.Representation.Classification.JuxtaposedSwapLifting`,
proved there for `p`-adic fields, for a nonarchimedean local field package. It
is derived from the regrouping theorem
`Langlands.AllFieldBZ.Parabolic.orderedProductRegrouping` and the adjacent
merge shapes of `Group.GL.AdjacentMergeShape`. It makes no literature assertion
and assumes no irreducibility, linkage or commutation result: the two-factor
swap is an explicit hypothesis.

Throughout, `F` is a nonarchimedean local field package with topological data
`T`, `r > 0`, `BlockShape.uniform N r hr` is the shape `(r, …, r)` with `N`
blocks, `σ : Fin N → SmoothRep (GL_r)` is a family with carriers in `Type uV`,
and `T.normalizedProductInductionFunctor B` is normalized parabolic induction
along a shape `B`.

## Results

- `merged_swap`: a shape with `L` blocks of size `r` and total `n₀` is, once
  `L = 2` is substituted (which forces `n₀ = 2 * r`), definitionally
  `uniform 2 r hr`. So an isomorphism `i(![σa, σb]) ≅ i(![σb, σa])` along
  `uniform 2 r hr` gives the same isomorphism for any two families `τ`, `τ'`
  over such a shape whose entries at positions `0` and `1` are `σa, σb` and
  `σb, σa`.
- `uniform_regroup`: for `j + 1 < N`, the product of `σ` along the uniform
  shape is isomorphic to the outer product, along the shape merging blocks `j`
  and `j + 1`, of the inner products of `σ` over the fibers of that merge. This
  is `orderedProductRegrouping` for the data `adjacentMerge`,
  `adjacentRefinement`, `adjacentBlockEquiv` and `adjacent_index` of the uniform
  shape.
- `uniform_adjacentSwap`: given an isomorphism
  `i(![σ j, σ (j+1)]) ≅ i(![σ (j+1), σ j])` along `uniform 2 r hr`, the products
  of `σ` and of `σ ∘ (j j+1)` along the uniform shape are isomorphic.

## Proof of `uniform_adjacentSwap`

Both products are regrouped with `uniform_regroup`. The transposition
`(j j+1)` does not change the uniform shape, so both regroupings use the same
merged shape and the same fibers. It suffices to give a fiberwise isomorphism of
the inner products, assembled with `Pi.isoMk` and `Functor.mapIso` of the outer
induction. By `adjacentBlockEquiv_val`, the label of position `k` in fiber `m`
is `m + k`, plus one when `j < m`.

- At an outer block `m ≠ j`, the fiber has length one
  (`adjacentRefinement_length_of_ne`) and its label is neither `j` nor `j + 1`.
  The transposition fixes it, so the two inner families are equal.
- At the merged block `m = j`, the fiber has length two
  (`adjacentRefinement_length_merged`), with labels `j` and `j + 1`. The inner
  families are `σ j, σ (j+1)` and `σ (j+1), σ j`, and `merged_swap` applies the
  hypothesis.
