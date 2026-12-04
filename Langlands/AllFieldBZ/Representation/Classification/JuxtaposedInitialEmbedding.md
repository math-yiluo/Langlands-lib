# Embedding into the initial shuffle product

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
embedding of `Langlands.Representation.Classification.JuxtaposedInitialEmbedding`,
proved there for `p`-adic fields, for a nonarchimedean local field package.

## Result

`exists_injective_initShuffle`: let `ρ` be a cuspidal datum represented by a
supercuspidal `A` of `GL_r`, `r = ρ.rank`, and let `d` be a two-segment datum of
degree `(q + l) r` with segment socles, whose segment `Δ₀` (index `0`) has base
`ν^l ρ` and length `q` and whose segment `Δ₁` (index `1`) has base `ρ` and
length `l`. Then the product `d.induced = ⟨Δ₀⟩ × ⟨Δ₁⟩` has an injective
intertwining map into the normalized induction along
`BlockShape.uniform (q + l) r` of `shuffleFactors T A (initShuffle q l) l 0`,
that is, of
`ν^l A, …, ν^(l+q-1) A, A, ν A, …, ν^(l-1) A`.

## Proof

Each segment socle comes with an injective map `J j` into its increasing
segment induction `T.segmentInduced (segs j) (A' j)`, part of
`HasSegmentSocles`. The published
`SegmentEdge.normalizedProductInducedMap_injective` makes the induced map `J₁`
of the two block maps on the normalized product along `segmentShape` injective.

To identify the target, the uniform shape `(r, …, r)` with `q + l` blocks is
regrouped along the two segments: the refinement `S j` is the uniform shape of
segment `j`, and `finSigmaFinEquiv` (cast along `q + l`) is the order-preserving
relabelling of blocks, with order compatibility from
`BlockShape.finSigmaFinEquiv_lt_iff` and `index_index_eq_of_lt_iff`. The
published `Langlands.AllFieldBZ.Parabolic.orderedProductRegrouping` gives the
induction-in-stages isomorphism.

On the fiber of segment `j`, the initial shuffle exponent at the `k`-th position
is `k + a j`, where `a = ![l, 0]`
(`shuffleExponent_initShuffle_of_lt`, `shuffleExponent_initShuffle_of_le` and
`val_finSigmaFinEquiv_fin_two`). The published
`TwoSegmentShuffle.nonempty_cast_segmentFactor_iso` identifies each factor
`ν^(k + a j) A`, after the rank cast, with the `k`-th factor of the segment
induction of segment `j`. Mapping these isomorphisms through the inner
inductions identifies each inner product with `T.segmentInduced (segs j) (A' j)`.
Composing the inverse of the resulting isomorphism with `J₁` gives the
injective map.
