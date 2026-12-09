# Archimedean normalized presentations with specified witnesses

The module restates the definition `IsNormalizedPresentation` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized` with its witnesses
fixed, and proves existence for given Langlands parameters of the blocks. A global argument
that compares the normalizing factors at an archimedean place with global `L`- and
`ε`-factors needs to know which parameters `ds` and which unnormalized presentation `P₀`
enter the normalization; `IsNormalizedPresentation` hides both behind an existential.

## Definitions

`F` is `ℝ` or `ℂ` with its Borel σ-algebra, `S : ParameterSystem F` is its archimedean
Langlands data, and `a ∈ Fˣ` indexes the additive character `ψ_a`, as in the module
`Normalized`.

- `IsNormalizedPresentationWith S a σ π ds P₀ P` is the body of
  `IsNormalizedPresentation S a σ π P` with the witnesses `ds` and `P₀` fixed. It says that
  `ds` are Langlands parameters of the blocks `π` (`IsBlockParameters S π ds`), that `P₀`
  presents the unnormalized operators `M(σ, π, ·)` for the Haar measure
  `S.selfDualMeasure a` self-dual for `ψ_a` (`IsUnnormalizedPresentation`), and that for
  every `s ∈ ℂ^m`
  `(r_num(s) den₀(s)) • num(s) = (den(s) r_den(s)) • num₀(s)`,
  with `r_num = normalizingNumerator S σ ds`, `r_den = normalizingDenominator S σ ds a`, and
  `(den, num)`, `(den₀, num₀)` the denominators and numerators of `P` and `P₀`. Where the
  denominators and `r_num` do not vanish, this is `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`.

## Results

- `IsNormalizedPresentationWith.isNormalizedPresentation`: a presentation with specified
  witnesses is a presentation of `N(σ, π, ·)` in the sense of `IsNormalizedPresentation`
  (the witnesses are `ds` and `P₀`).
- `exists_isNormalizedPresentationWith`: under the hypotheses of
  `exists_normalizedPresentation_of_parameters` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence`),
  namely unnormalized presentations for every Haar measure
  (`UnnormalizedPresentationExistenceFor F`), entire pair `ε`-factors, pair `L`-factors
  regular in the right half-plane cut out by the exponents, irreducible admissible blocks
  and block parameters `ds`, there are `P₀` and `P` with
  `IsNormalizedPresentationWith S a σ π ds P₀ P`, for every permutation `σ`.
- `exists_realNormalizedPresentationWith`: for `realParameterSystem`, irreducible
  admissible blocks of `GL_N(ℝ)` and block parameters `ds`, such `P₀` and `P` exist with no
  further hypothesis. The unnormalized presentations come from
  `realUnnormalizedPresentationExistence`.
- `exists_complexNormalizedPresentationWith`: the same for `complexParameterSystem` and
  blocks of `GL_N(ℂ)`, assuming `UnnormalizedPresentationExistenceFor ℂ`; this module does
  not prove that hypothesis.

## Proof

`exists_isNormalizedPresentationWith` repeats the proof of
`exists_normalizedPresentation_of_parameters` and keeps its witnesses. Take the presentation
`P₀` of `M(σ, π, ·)` for `S.selfDualMeasure a`. Its denominator is entire and not
identically zero, so the points where it does not vanish are dense
(`Langlands.Analysis.SeveralComplex.dense_ne_zero`). The points where `normalizingNumerator
S σ ds` does not vanish form an open set, nonempty by `exists_normalizingNumerator_ne_zero`.
At a point `t` of both sets, `normalizePresentation P₀` gives a family `P` with denominator
`r_num · den₀` and numerators `r_den • num₀`, and both sides of the cleared identity equal
`(r_num(s) den₀(s) r_den(s)) • num₀(s)`.

For `ℝ` and `ℂ` the `ε`-factors are entire by `realPairEpsilon_differentiable` and
`complexPairEpsilon_differentiable`, and the pair `L`-factors are regular in the right
half-plane by `realPairLFactorRightHalfPlaneRegularity` and
`complexPairLFactorRightHalfPlaneRegularity`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed p. 607: the normalization `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)` for
the Haar measure self-dual for `ψ`, where `r(σ, π, s)` is the product over the inversions
`(i, j)` of `σ` of
`L(s_i - s_j, π_i × π̃_j) / (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))`,
with the archimedean factors of the Langlands parameters. Fixing the witnesses is internal
to the Library's notion of a presentation.
