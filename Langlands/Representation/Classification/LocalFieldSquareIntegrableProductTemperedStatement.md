# A product of square-integrable representations of `GL_n` is tempered

`LocalFieldSquareIntegrableProductTemperedStatement` states Jacquet's theorem on products of
square-integrable representations of `GL_r(F)`, for a nonarchimedean local field `F` given by
instances (`IsNonarchimedeanLocalField`): for a block shape `B = (r₁, …, r_k)` of `r` and
irreducible square-integrable representations `σᵢ` of `GL_{rᵢ}(F)`, the product
`σ₁ × ⋯ × σ_k` is irreducible and, for every Haar measure on `GL_r(F) / Z`, tempered modulo the
centre.

This file states the result and does not prove it.

## Conventions

- Representations are complex. The product is `T.normalizedProductInduced B σ`, the normalized
  parabolic induction of `σ 0 ⊗ ⋯ ⊗ σ (k-1)` from the standard upper block parabolic subgroup of
  type `B`, where `T` is the topological local-field data `LocalFieldData.ofInstances F`.
- `JacquetLanglands.IsSquareIntegrable σ`: for every Borel Haar measure on `GL_s(F) / Z`, `σ` is
  admissible, has a unitary central character and square-integrable absolute matrix
  coefficients on the central quotient.
- `IsTemperedModCenter Π μ` (module `Langlands.Representation.Classification.Tempered`): `Π` is
  admissible and, for some unitary central character, its absolute matrix coefficients lie in
  `L^{2+ε}` of `GL_r(F) / Z` with the Haar measure `μ`, for every `ε > 0`. The central quotient
  carries its Borel σ-algebra, and the statement asks this for every Haar measure on it.

These are the square-integrable and tempered representations of Kudla §2.2: a tempered
representation has a unitary central character and matrix coefficients in `L^{2+ε}(Z\G)` for
all `ε > 0`.

## Relation to the source

Kudla's Proposition 2.2.1 (Jacquet) says that the tempered representations are exactly the
products `Q(Δ₁, …, Δ_r)` of square-integrable `Q(Δᵢ)`. The discussion following it explains
that two segments of square-integrable representations are never linked, so by Theorem 1.2.5 (d)
such a product is irreducible, and that it is tempered. The statement asserts these two facts,
irreducibility and temperedness, for every product of irreducible square-integrable
representations.

## Sources and provenance

- S. S. Kudla, *The local Langlands correspondence: the non-archimedean case*, in: Motives
  (Seattle, WA, 1991), Part 2, Proc. Sympos. Pure Math. 55, Amer. Math. Soc., 1994,
  pp. 365–391. Source `kudla-1994-local-langlands-nonarchimedean`: §2.2, printed pp. 372–373:
  the definition of tempered representations, and Proposition 2.2.1 with the discussion
  following it.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`: §3.5,
  "Page 19 of 33": the proof of Proposition 3.20 relies on this fact for the linear group
  without stating it separately.
