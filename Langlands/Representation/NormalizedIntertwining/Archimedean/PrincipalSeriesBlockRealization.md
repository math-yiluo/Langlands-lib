# Principal series quotients of blocks as distributional quotients

The module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization`
realizes the `K`-finite functions of an irreducible admissible block as smooth vectors of a Banach
representation and deduces the distributional-quotient conclusion of
`PrincipalSeriesDistributionQuotientFor` for a block that is a quotient of a principal series with
the Banach extension property.

## Setting

`F` is `ℝ` or `ℂ` (an `RCLike` field), `G = GL_n(F)` and `K = unitaryCompact F n`. A block
`π : Block F n` (module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`) is a
space of smooth functions of moderate growth on `G` stable under right translations and right
derivatives; `π.KFinite` is the space of its `K`-finite functions with the `K`-action `π.gkRep`
(right translation) and the action `π.gkLie` of `ℂ ⊗_ℝ 𝔤𝔩_n(F)` (right derivatives).
`HasWordGrowth N f` (module `BlockUniformGrowth`) says that every iterated right derivative of `f`
is `O(unitHeight ^ N)`. `R = HeightWeightedRightTranslation.representation (N + 1)` is the
height-weighted right translation representation on `C₀(G, ℂ)`, and `weightedVector` (module
`HeightWeightedSmoothVectors`) divides a function by `unitHeight ^ (N + 1)`.

## Declarations

In the namespace `Langlands.NormalizedIntertwining.Archimedean.PrincipalSeriesBlockRealization`,
for a block `π` and `hN : ∀ f ∈ π.KFinite, HasWordGrowth N f`:

- `hasHeightDerivativeBound_of_mem π hN f`: every `f ∈ π.KFinite` satisfies
  `HasHeightDerivativeBound F n N f`.
- `blockRealization π hN`: the complex-linear map `π.KFinite → DerivativeSmoothVectors 𝓘G R`,
  `f ↦ weightedVector f`.
- `blockRealization_gkRep`: `blockRealization` carries `π.gkRep k` to the action of
  `k ∈ K` on smooth vectors.
- `blockRealization_gkLie`: `blockRealization` carries `π.gkLie (1 ⊗ X)` to the Lie derivative
  `DerivativeSmoothVectors.operator 𝓘G R X`.
- `weightedEval n N`: the continuous linear functional `φ ↦ unitHeight 1 ^ (N + 1) · φ(1)` on
  `C₀(G, ℂ)`.
- `weightedEval_translate_weightedVector`: `weightedEval n N (R(g) (weightedVector hW)) = W g`
  for every `W` with `HasHeightDerivativeBound F n N W`.

In the namespace `Langlands.NormalizedIntertwining.Archimedean`:

- `distributionQuotient_of_surjective`: let `π` be an irreducible admissible block, `χ` a
  sequence of continuous characters of `Fˣ` with `PrincipalSeriesBanachExtension F n χ` (for
  Banach spaces in `Type`), and `B` a surjective complex-linear map from the `K`-finite functions
  of `principalSeries F n χ` onto `π.KFinite` that commutes with the actions of `K`
  (`principalSeriesRep` and `π.gkRep`) and of `1 ⊗ X` for real matrices `X`
  (`principalSeriesLie` and `π.gkLie`). Then there are finitely many words `D_j` of
  skew-Hermitian matrices, coefficients `c_j` and finite Borel measures `ν_j` on `K` such that
  `distributionTransform F D c ν` maps the `K`-finite functions of `principalSeries F n χ` into
  and onto `π.KFinite`; this is the conclusion of `PrincipalSeriesDistributionQuotientFor` for
  `π`, with the same `χ`.

## Proof

By `exists_uniform_hasWordGrowth` there is one exponent `N` with `HasWordGrowth N f` for all
`f ∈ π.KFinite`. The `(𝔤, K)`-equivariance of `blockRealization` follows from
`translate_weightedVector_apply` and `lieDerivative_weightedVector`, since the actions on
`π.KFinite` are right translation and right differentiation of functions. Hence
`ι = blockRealization ∘ B` is a smooth `(𝔤, K)`-intertwiner into the smooth vectors of the
continuous representation `R` (`heightWeightedRightTranslation`). For each `K`-finite `w` of the
principal series, `g ↦ weightedEval (R(g) (ι w))` is the function `B w`, by
`weightedEval_translate_weightedVector`; these functions lie in `π.KFinite` and, `B` being
surjective, exhaust it. `distributionQuotient_of_realization` (module
`PrincipalSeriesBanachDistribution`) then gives the measures and words.

## Origin

This is the realization step of the standard argument that an irreducible admissible
representation is a quotient of a principal series in the sense of distributions: the
`K`-finite vectors, being of uniform moderate growth, embed in a Banach representation by a
height weight, and matrix coefficients against evaluation at the identity recover the functions
(Casselman's subrepresentation theorem combined with the Casselman–Wallach globalization;
Wallach, *Real Reductive Groups II*).
