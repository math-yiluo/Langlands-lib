# Irreducible admissible blocks are distributional quotients of principal series

Lean module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotientProof`.

## Statement

The theorem `principalSeriesDistributionQuotient`, in the namespace
`Langlands.NormalizedIntertwining.Archimedean`, proves `PrincipalSeriesDistributionQuotient`.
This proposition is defined in
`Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient`.
It is the conjunction of `PrincipalSeriesDistributionQuotientFor ℝ` and
`PrincipalSeriesDistributionQuotientFor ℂ`.

For `F = ℝ` or `ℂ`, `PrincipalSeriesDistributionQuotientFor F` concerns every irreducible
admissible block `π : Block F n` of `GL_n(F)`, with `K = unitaryCompact F n` carrying its Borel
σ-algebra. For each such `π` it asserts the existence of the following data:

- characters `χ_0, χ_1, …` of `Fˣ`, each continuous, multiplicative and taking `1` to `1`;
- finitely many words `D_j` of skew-Hermitian matrices, that is, words in the Lie algebra of
  `K`, with complex coefficients `c_j` and finite measures `ν_j` on `K`.

These data must satisfy two conditions. First, the operator
`distributionTransform F D c ν`, with value `Σ_j c_j ∫_K (R(D_j) R(g) f)(k) dν_j(k)` at `g`,
maps the `K`-finite functions of `principalSeries F n χ` into `π.KFinite`. Second, every
function in `π.KFinite` is such an image.

## Proof

The proof is a pair of two Library theorems from the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient`.
Both are in the namespace `Langlands.NormalizedIntertwining.Archimedean.BlockPrincipalSeriesQuotient`.

- The real component is `principalSeriesDistributionQuotientFor_real`, which proves
  `PrincipalSeriesDistributionQuotientFor ℝ` without hypotheses.
- The complex component is `principalSeriesDistributionQuotientFor_complex_of_banachExtension`.
  It derives `PrincipalSeriesDistributionQuotientFor ℂ` from
  `ComplexPrincipalSeriesBanachExtensionStatement` for Banach spaces in `Type`. That hypothesis
  is supplied by `complexPrincipalSeriesBanachExtension` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtension`).
  This theorem proves the statement for Banach spaces in an arbitrary universe, and Lean
  instantiates that universe to `0` from the expected type.

The two theorems carry the mathematical content, which their modules document. In outline, an
irreducible admissible block is first written as a `(𝔤, K)`-quotient of the `K`-finite
principal series of a list of `n` characters. Over `ℝ` this is the quotient form of Casselman's
subrepresentation theorem (`realPrincipalSeriesQuotient`). Over `ℂ` it is the Langlands quotient
theorem for standard modules (`complexLanglandsQuotient`).

The quotient map is then extended to the smooth vectors of a Banach realization of the block.
This uses the Banach extension property `PrincipalSeriesBanachExtension` of the principal series:

- over `ℝ` it is proved in `RealPrincipalSeriesBanachExtension`;
- over `ℂ` it is `complexPrincipalSeriesBanachExtension`.

Evaluation of the extended map at the identity is a continuous functional. It is bounded by
finitely many derivative norms on `K`. The module `FiniteMeasureRepresentation` represents such
a functional by finite measures. The module `PrincipalSeriesBanachDistribution` then turns this
representation into the operator `distributionTransform`.

## Origin

The proposition is the distributional form of Casselman's theorem for `GL_n(ℝ)` and
`GL_n(ℂ)`. Casselman's subrepresentation theorem makes an irreducible Harish-Chandra module a
quotient of a principal series. The Casselman–Wallach extension of the quotient map
(J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
arXiv:0812.1684v3, registered as `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`:
Theorem 10.6, PDF p. 45, and Proposition 11.2, PDF pp. 46–47) then yields the measures on `K`.
The Markdown of `PrincipalSeriesDistributionQuotient` describes this derivation with its
sources.
