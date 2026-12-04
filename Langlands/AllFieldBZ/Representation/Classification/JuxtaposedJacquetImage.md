# Images of Jacquet modules of subrepresentations

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
results of `Langlands.Representation.Classification.JuxtaposedJacquetImage`,
proved there for `p`-adic fields, for a nonarchimedean local field package. It
is derived from the exactness of normalized Jacquet restriction on smooth
representations, which the Library proves as `T.normalizedJacquetMap_exact`
(module `Langlands.AllFieldBZ.Representation.Parabolic.NormalizedJacquetExactnessProof`),
and makes no literature assertion of its own.

Fix a block shape `C` of `n` and a representation `π` of `GL_n`. For a
subrepresentation `X` of `π`, `subtypeMap X` is its inclusion and
`stepQuotient X Y` is the quotient `Y / X` for `X ≤ Y`.

## Results

- `normalizedJacquetMap_injective`: the normalized Jacquet map of an injective
  intertwining map into a smooth representation is injective.
- `jacquetImage X`: the image of the normalized Jacquet module of `X` in that of
  `π`, with `mem_jacquetImage` (its elements are the images of vectors of `X`),
  `jacquetImage_mono` and `jacquetImage_top`.
- `jacquetImageEquiv`: for smooth `π`, the normalized Jacquet module of `X` is
  equivalent to `jacquetImage X`.
- `jacquetImage_inf`: for smooth `π`, `jacquetImage (X ⊓ Y)` is
  `jacquetImage X ⊓ jacquetImage Y`.
- `jacquetImage_strictMono`: for smooth `π`, if every nonzero step quotient
  `Y / X` has a nonzero normalized Jacquet module along `C`, then `jacquetImage`
  is strictly monotone.

## Proofs

`normalizedJacquetMap_injective`: apply exactness to the short exact sequence
given by the map and the quotient by its range.

`jacquetImageEquiv`: `rangeEquivOfInjective` of the injective Jacquet map of
`subtypeMap X`.

`jacquetImage_inf`: one inclusion is monotonicity. For the other, take the
image of `x ∈ X` that also equals the image of some `y ∈ Y`. The map from
`X / (X ⊓ Y)` to `π / Y` is injective, and `π / Y` is smooth, so the image of
`x` in the Jacquet module of `X / (X ⊓ Y)` is zero. Exactness for
`X ⊓ Y → X → X / (X ⊓ Y)` then puts the image of `x` in the image of the
Jacquet module of `X ⊓ Y`, hence in `jacquetImage (X ⊓ Y)`.

`jacquetImage_strictMono`: if `X < Y` had equal images, every vector `y ∈ Y`
would have the same Jacquet image as some `x ∈ X`. Injectivity of the Jacquet
map of `Y → π` moves this equality to the Jacquet module of `Y`, and applying
the quotient map to `Y / X` sends every element of its Jacquet module to zero.
This contradicts the positivity hypothesis for the nonzero quotient `Y / X`.
