# The possible proper subrepresentation in the juxtaposed case

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates for a
nonarchimedean local field package the results of the `p`-adic modules
`Langlands.Representation.Classification.JuxtaposedUniqueProperSub` and
`JuxtaposedUnionSeparation`. It shows that the reverse product has at most one
nonzero proper subrepresentation and that no nonzero subrepresentation looks
like the socle of the union.

The setting is that of `JuxtaposedJacquetCover`: `⟨Δ₀⟩ × ⟨Δ₁⟩ = d.induced`,
with `Δ₀` of base `ν^l ρ` and length `q`, `Δ₁` of base `ρ` and length `l`,
`C = BlockShape.uniform (q + l) ρ.rank`, and `τ_S` the shuffle tensor of `S`.

## Results

- `hasMultiplicityFreeCompositionSeries_jacquet`: assume
  `TwoSegmentSocleShuffleJacquetStatement`. The normalized Jacquet module of
  `⟨Δ₀⟩ × ⟨Δ₁⟩` along `C` has a multiplicity-free composition series.
- `eq_of_ne_bot_of_ne_top_induced`: under the same assumption, any two
  subrepresentations of `⟨Δ₀⟩ × ⟨Δ₁⟩` that are neither `⊥` nor `⊤` are equal.
- `not_nonempty_equiv_of_ne_bot`: for `q, l > 0`, let `σ` be a representation
  of `GL_((q+l) r)` whose normalized Jacquet module along `C` is equivalent to
  `τ_{idShuffle q l}`. Then no nonzero subrepresentation of `⟨Δ₀⟩ × ⟨Δ₁⟩` is
  equivalent to `σ`.

## Proofs

`hasMultiplicityFreeCompositionSeries_jacquet`: the shuffle count gives a
composition series and writes the multiplicity of each factor `τ` as the number
of shuffles `S` of size `q` with `τ_S` equivalent to `τ`. By
`eq_of_shuffleTensor_equiv` of `JuxtaposedShuffleDistinct`, at most one shuffle
qualifies, so each multiplicity is at most one, and
`hasMultiplicityFreeCompositionSeries_of_le_one` concludes.

`eq_of_ne_bot_of_ne_top_induced`: apply the lattice lemma
`Langlands.Classification.JuxtaposedShuffle.eq_of_ne_bot_of_ne_top` of
`JuxtaposedSupportLattice` to the multiplicity-free Jacquet module and the map
`jacquetImage`, with "equivalent to `τ_{idShuffle q l}`" as the excluded
factor. Its inputs are:

- strict monotonicity, `jacquetImage_strictMono`, whose positivity hypothesis
  is `nontrivial_jacquet_stepQuotient` for the embedding
  `exists_injective_initShuffle` into the induction of the initial shuffle
  family. That family is quasicuspidal by the published
  `Langlands.AllFieldBZ.CuspidalSupport.glCuspidalTensor`;
- preservation of intersections, `jacquetImage_inf`;
- the cover property, `mem_jordanHolderSupport_jacquetImage_of_ne_id`: every
  factor other than the excluded one occurs in the image of every nonzero
  subrepresentation.

`not_nonempty_equiv_of_ne_bot`: suppose `X ≠ ⊥` is equivalent to `σ`.
`exists_ne_zero_jacquet_hom_shuffle` for the initial shuffle (which differs from
the identity shuffle when `q, l > 0`, `initShuffle_ne_idShuffle`) gives a
nonzero map `J(X) → τ_{initShuffle q l}`. Transporting along the induced
equivalence of Jacquet modules (`normalizedJacquetEquiv`) and the given
equivalence of `J(σ)` with `τ_{idShuffle q l}` gives a nonzero map
`τ_{idShuffle q l} → τ_{initShuffle q l}`. Both tensors are irreducible
(`TwoSegmentShuffle.shuffleTensor_isIrreducible`), so the map is bijective and
the two tensors are equivalent. `eq_of_shuffleTensor_equiv` then makes the two
shuffles equal, contradicting `initShuffle_ne_idShuffle`.
