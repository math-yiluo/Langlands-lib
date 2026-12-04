# The nonidentity shuffle factors of every nonzero Jacquet image

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
results of `Langlands.Representation.Classification.JuxtaposedJacquetCover`,
proved there for `p`-adic fields, for a nonarchimedean local field package.

The setting is that of `exists_injective_initShuffle` in
`JuxtaposedInitialEmbedding`: `d` is a two-segment datum with segment socles,
`Δ₀` has base `ν^l ρ` and length `q`, `Δ₁` has base `ρ` and length `l`, `A`
represents `ρ`, and `C = BlockShape.uniform (q + l) ρ.rank`. For a shuffle set
`S`, `τ_S` is the shuffle tensor of `shuffleFactors T A S l 0`, and `J` is the
normalized Jacquet functor along `C`.

## Results

- `exists_ne_zero_jacquet_hom_of_injective`: if `π` embeds into the product of
  a family `σ` along `C` and that product is isomorphic to the product of `σ'`,
  then every nonzero subrepresentation `X` of `π` has a nonzero map from `J(X)`
  to the external tensor product of `σ'`.
- `mem_jordanHolderSupport_jacquetImage`: for smooth `π` and an irreducible
  composition factor `τ` of `J(π)`, a nonzero map `J(X) → τ` makes `τ` a
  composition factor of `jacquetImage X`.
- `exists_ne_zero_jacquet_hom_shuffle`: for every shuffle `S` with `#S = q`
  other than `idShuffle q l`, every nonzero subrepresentation `X` of
  `d.induced = ⟨Δ₀⟩ × ⟨Δ₁⟩` has a nonzero map `J(X) → τ_S`.
- `mem_jordanHolderSupport_jacquetImage_of_ne_id`: assume
  `TwoSegmentSocleShuffleJacquetStatement`. Every composition factor of
  `J(⟨Δ₀⟩ × ⟨Δ₁⟩)` that is not equivalent to `τ_{idShuffle q l}` is a
  composition factor of `jacquetImage X` for every nonzero subrepresentation `X`.

## Proofs

`exists_ne_zero_jacquet_hom_of_injective`: compose the inclusion of `X`, the
embedding and the isomorphism of products. The composite is nonzero because all
three maps are injective and `X ≠ ⊥`. The published Frobenius evaluation
`Langlands.AllFieldBZ.CuspidalSupport.exists_ne_zero_normalizedJacquet_hom`
turns a nonzero map into an induced representation into a nonzero map out of
the Jacquet module.

`mem_jordanHolderSupport_jacquetImage`: precompose the map with the inverse of
`jacquetImageEquiv` to get a nonzero map out of `jacquetImage X`, and apply
`jordanHolderSubobjectSimpleMapDetection` to the inclusion of `jacquetImage X`
in `J(π)`.

`exists_ne_zero_jacquet_hom_shuffle`: `exists_injective_initShuffle` embeds the
product into the induction of the initial shuffle family, and
`shuffle_induced_iso` of `JuxtaposedShuffleInducedIso` identifies that induction
with the induction of the family of `S`. Apply
`exists_ne_zero_jacquet_hom_of_injective`.

`mem_jordanHolderSupport_jacquetImage_of_ne_id`: the shuffle count of
`TwoSegmentSocleShuffleJacquetStatement` writes the multiplicity of `τ` as the
number of shuffles `S` of size `q` with `τ_S` equivalent to `τ`. A positive
multiplicity gives such an `S`, which is not the identity shuffle because `τ`
is not equivalent to `τ_{idShuffle q l}`. The previous two results then make
`τ` a composition factor of `jacquetImage X`.
