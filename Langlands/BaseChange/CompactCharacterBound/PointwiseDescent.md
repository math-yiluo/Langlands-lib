# Local values of distributions through open embeddings and test pushforwards

This module moves pointwise information about distributions, in the form of local values
(`HasLocalValue`, module `Langlands.JacquetLanglands.LocalCharacter`), through the maps of the
semisimple descent of characters. A distribution `Θ` on `X` has the local value `c` at `x`
relative to a measure `μ` if `Θ f = c ∫ f dμ` for every test `f` supported in some open
neighbourhood of `x`. All spaces are locally compact, Hausdorff and totally disconnected
where the results need it.

## Results

- `exists_isCompact_isClopen_superset`: every compact set lies in a compact clopen set.
- `restrictAlong` restricts a test supported in the image of an open embedding `j` to the
  source of `j`. `openEmbeddingTestExtension_restrictAlong` shows that extending the
  restriction recovers the test, and two support lemmas track supports.
- `integral_openEmbeddingTestExtension_mul`: integrating an extended test times a function
  against `ν` is integrating against `ν.comap j`.
- `HasLocalValue.comp_openEmbeddingTestExtension`: a local value of `Θ` at `j x` is a local
  value of `Θ ∘ (extension along j)` at `x`, relative to `ν.comap j`.
- `hasLocalValue_of_openEmbeddingTestExtension`: conversely, if `Θ` agrees with `Θ'` through
  extension along `j` on the tests supported in `j⁻¹ C` for an open `C`, and `j x ∈ C`, then a
  local value of `Θ'` at `x` is a local value of `Θ` at `j x`.
  `hasLocalValue_of_extendZero` is the case of the inclusion of an open subset, with extension
  by zero (`extendZero_eq_openEmbeddingTestExtension`).
- `image_mem_nhds_of_isTestPushforward`: a continuous map `p` that carries a test pushforward
  `P` between measures with full support is open at every point. The function `P χ_K` is
  locally constant, and its value at `p x` is nonzero because the pushforward of `μ` restricted
  to `K` has the density `P χ_K`. Every point where `P χ_K` is nonzero lies in `p(K)`.
- `hasLocalValue_of_tensor`: if `D ∘ P = μ₁ ⊗ T` with `P` a test pushforward along `q`, then a
  local value `c` of `D` at `q z` is a local value of `T` at `z.2`, relative to `μ₂`. The proof
  evaluates both sides on `χ_{K₁} ⊗ f` with `K₁` a compact open neighbourhood of `z.1`, and
  divides by `∫ χ_{K₁} dμ₁ ≠ 0`.
- `character_distribution_openEmbeddingTestExtension`: on tests extended from an open subgroup
  `i : G → H`, the character distribution of `π` is the character distribution of `π ∘ i` for
  the Haar measure `ν.comap i`. The integrated actions agree, by
  `integral_openEmbeddingTestExtension_mul` applied to the matrix coefficients.
- `HasCharacterValue.hasLocalValue_of_openEmbedding`: a character value of the restriction
  `π ∘ i` at `g` is a local value of the character distribution of `π` at `i g`, for every Haar
  measure `ν` on `H`.

## Use

`Langlands.BaseChange.CompactCharacterBound.CompactBoundReduction` uses these results to move a
character value of a representation of `GL_n(F)` down to the slice distribution of the
semisimple descent. The steps are restriction to an open subgroup, translation to a coset,
the test pushforward along the conjugation map, and extension by zero.
