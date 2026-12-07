# Distributional quotients from Banach extensions of principal-series intertwiners

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachDistribution`.

Throughout, `F` is `ℝ` or `ℂ` (any `RCLike F`), `G = GL_n(F)`, `K = unitaryCompact F n`, and
`principalSeries F n χ` is the smooth minimal principal series. `K` carries the Borel
measurable space, as in `PrincipalSeriesDistributionQuotientFor`.

## Definition

`wordRestriction χ Xs`: the complex-linear map from `principalSeries F n χ` to `C(K, ℂ)` sending
`h` to the restriction to `K` of its iterated right derivative `R(Xs) h`
(`iteratedRightDerivative`). Linearity comes from `iteratedRightDerivative_add` and
`iteratedRightDerivative_smul`, continuity from the smoothness of `R(Xs) h`.

## Results

`exists_distributionTransform_eq`. Assume `PrincipalSeriesBanachExtension F n χ`. Let `R` be a
jointly continuous representation of `G` on a complex Banach space `E`, `ι` a `(𝔤, K)`-intertwiner
(`IsSmoothGKIntertwiner`) from the `K`-finite functions of `principalSeries F n χ` into the smooth
vectors of `R`, and `ℓ : E →L[ℂ] ℂ`. Then there are `r`, words `D_j` (`j < r`) all of whose letters
are skew-Hermitian, coefficients `c_j` and finite Borel measures `ν_j` on `K` with

  `distributionTransform F D c ν w g = ℓ(R(g) ι(w))`

for every `K`-finite `w` and every `g ∈ G`.

`distributionQuotient_of_realization`. If moreover `χ` consists of continuous characters, `π` is
a block of `GL_n(F)`, every matrix coefficient `g ↦ ℓ(R(g) ι(w))` lies in `π.KFinite`, and every
element of `π.KFinite` is such a matrix coefficient, then the conclusion of
`PrincipalSeriesDistributionQuotientFor` holds for `π` with these `χ`: `distributionTransform`
maps the `K`-finite functions of `principalSeries F n χ` into `π.KFinite` and onto it.

## Proof of `exists_distributionTransform_eq`

1. `PrincipalSeriesBanachExtension` gives a linear map `T` from `principalSeries F n χ` to `E`
   extending `ι` (`T w = ι(w)` for `K`-finite `w`), equivariant (`T(R(g) h) = R(g) T(h)`), with a
   finite set `S` of words and a constant `C` such that `‖T h‖ ≤ C · B` whenever `B` bounds
   `|R(Xs) h|` on `K` for all `Xs ∈ S`.
2. `CompactWords.exists_compactWordBound_finset` (module `PrincipalSeriesCompactWords`) replaces
   `S` by a finite set `S'` of words with skew-Hermitian letters and a constant `C'`: a bound `B` on
   `|R(D) h|` over `K` for `D ∈ S'` gives the bound `C' · B` for the words of `S`.
3. So the functional `Φ = ℓ ∘ T` satisfies `‖Φ h‖ ≤ ‖ℓ‖ · C · C' · B` whenever
   `‖wordRestriction χ D h (k)‖ ≤ B` for all `D ∈ S'` and `k ∈ K`.
4. `K` is compact (`CompactWords.isCompact_unitaryCompact`), Hausdorff and Borel, so
   `Langlands.Analysis.FiniteMeasureRepresentation.exists_measures` gives finite measures
   `ν_{D,s}` (`D ∈ S'`, `s ∈ Fin 4`) with
   `Φ h = ∑_{D ∈ S'} ∑_s coeff s · ∫_K R(D) h dν_{D,s}`, `coeff = ![1, -1, -i, i]`.
5. Enumerate `S' × Fin 4` by `Fin r` (`Fintype.equivFin`) and take `D_j`, `c_j = coeff s`,
   `ν_j = ν_{D,s}` accordingly. For `K`-finite `w` and `g ∈ G`, the right translate `R(g) w` is in
   the principal series (`rightTranslation_mem_principalSeries`), and
   `distributionTransform F D c ν w g = Φ(R(g) w) = ℓ(T(R(g) w)) = ℓ(R(g) T(w)) = ℓ(R(g) ι(w))`.

`distributionQuotient_of_realization` follows: by the first result `distributionTransform F D c ν w`
is the matrix coefficient `g ↦ ℓ(R(g) ι(w))`, so the two hypotheses on matrix coefficients are the
two required properties of `distributionTransform`.

## Provenance

Internal to the Library. This is the step from a continuous extension of an intertwiner to all
smooth principal-series vectors (the Casselman–Wallach theorem for the minimal principal series)
to a description of the matrix coefficients by a distribution of finite order on `K`: a
continuous functional on the smooth principal series is bounded by finitely many `C^k`-seminorms
on `K`, hence given by finite measures applied to derivatives.
