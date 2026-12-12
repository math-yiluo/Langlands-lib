# The factors of an essentially tempered product share their exponent

`LocalFieldEssentiallyTemperedProductExponentStatement` states a consequence of the Langlands
classification for `GL_r(F)`, for a nonarchimedean local field `F` given by instances
(`IsNonarchimedeanLocalField`). Let `B = (r₁, …, r_k)` be a block shape of `r`, let `ρᵢ` be
irreducible essentially square-integrable representations of `GL_{rᵢ}(F)`, and let `π` be an
irreducible representation of `GL_r(F)` that is essentially tempered modulo the centre for every
Haar measure on `GL_r(F) / Z` and isomorphic to the product `ρ₁ × ⋯ × ρ_k`. Then one real `e`
makes every `ρᵢ ν^{-e}` square-integrable, where `ν = |det|`.

This file states the result and does not prove it.

## Conventions

- Representations are complex. The product is `T.normalizedProductInduced B ρ`, the normalized
  parabolic induction of `ρ 0 ⊗ ⋯ ⊗ ρ (k-1)` from the standard upper block parabolic subgroup of
  type `B`, where `T` is the topological local-field data `LocalFieldData.ofInstances F`.
- `ν` on `GL_s(F)` is `JacquetLanglands.determinantNorm F s`, `g ↦ |det g|`, and `ρ ν^{-e}` is
  `realPowerTwist (JacquetLanglands.determinantNorm F s) (-e) ρ`.
- `JacquetLanglands.IsSquareIntegrable σ`: for every Borel Haar measure on `GL_s(F) / Z`, `σ` is
  admissible, has a unitary central character and square-integrable absolute matrix
  coefficients on the central quotient. `JacquetLanglands.IsEssentiallySquareIntegrable ρ`:
  some `ρ ν^{-s}`, `s` real, is square-integrable.
- `IsEssentiallyTemperedModCenter ν π μ` (module
  `Langlands.Representation.Classification.Tempered`): for some real `e`, `π ν^{-e}` is tempered
  modulo the centre for the Haar measure `μ` on `GL_r(F) / Z`, that is, admissible with a
  unitary central character and absolute matrix coefficients in `L^{2+ε}` for every `ε > 0`.
  The central quotient carries its Borel σ-algebra, and the hypothesis asks this for every Haar
  measure on it.

These are the essentially square-integrable and essentially tempered representations of
Kudla §2.2: the essentially tempered representations are the twists of tempered ones by
characters.

## Relation to the source

The statement follows from Kudla's Proposition 2.2.1 and Theorem 2.2.2. Write
`ρᵢ = δᵢ ν^{xᵢ}` with `δᵢ` square-integrable, and let `π ν^{-e}` be tempered. Grouping the `δᵢ`
with equal exponents and ordering the exponents decreasingly gives, by Proposition 2.2.1, an
induced representation of the form of Theorem 2.2.2 (a), with exponents `xᵢ - e`. It has the same
composition factors as `ρ₁ν^{-e} × ⋯ × ρ_kν^{-e} ≅ π ν^{-e}` (Bernstein and Zelevinsky), so it
is irreducible and equal to its Langlands quotient. The tempered `π ν^{-e}` is also the
Langlands quotient of itself with the single exponent `0`, so the uniqueness in Theorem 2.2.2 (b)
forces every `xᵢ` to equal `e`, and every `ρᵢ ν^{-e} = δᵢ` is square-integrable.

## Sources and provenance

- S. S. Kudla, *The local Langlands correspondence: the non-archimedean case*, in: Motives
  (Seattle, WA, 1991), Part 2, Proc. Sympos. Pure Math. 55, Amer. Math. Soc., 1994,
  pp. 365–391. Source `kudla-1994-local-langlands-nonarchimedean`: §2.2, printed pp. 372–374:
  the definition of tempered and essentially tempered representations, Proposition 2.2.1 with
  the discussion following it, and Theorem 2.2.2.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`: §3.5,
  "Page 19 of 33": the proof of Proposition 3.20 relies on this fact for the linear group
  without stating it separately.
