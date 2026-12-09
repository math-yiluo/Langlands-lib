# The Hilbert spaces of the spectral transform on `[G]`

Module `Langlands.Global.AdelicRelativeSpectralTransformSpaces` defines the
coordinates and Hilbert spaces that form the domain of Getz–Hahn's
Eisenstein synthesis formula (10.24) on `[G] = A_G G(F) \ G(𝔸)`, whose
parameters lie in `i(𝔞_M^G)^*` rather than in Arthur's `i𝔞_P^*`: the
weighted space of families (10.22), its Weyl-compatible subspace, its
smooth compactly supported test families, and two compatibility predicates
relating coordinates to the Haar measures. The module proves two small
lemmas on null sets and the `Submodule` axioms of
`relativeSymmetricFamilySpace`; it states no theorem about automorphic
forms.

## Sources

- J. Getz and H. Hahn, *An introduction to automorphic representations*
  (2024), registered as `getz-hahn-2024-automorphic-representations`, §10.5,
  pp.281–282 (PDF pages 293–294). (10.22): the Hilbert space of families
  `F` of measurable functions `F_P : i(𝔞_M^G)^* → Ind_P^G(L²_disc([M]))`,
  `P ∈ 𝒫`, with `F_{P'}(wλ) = M(w, λ)F_P(λ)` for `w ∈ W(𝔞_M, 𝔞_{M'})`, and
  inner product `(F¹, F²) = ∑_P n_P⁻¹ ∫_{i(𝔞_M^G)^*} (F¹_P(λ), F²_P(λ)) dλ`;
  (10.23): `n_P = ∑_{P' ∈ 𝒫} |W(𝔞_M, 𝔞_{M'})|`. The book does not normalize
  `dλ`. It calls `F` compactly supported if every `F_P` is, and states that
  (10.24) converges absolutely for compactly supported `F` with values
  induced from an irreducible subrepresentation `V ≤ L²_disc([M])`.
- J. Arthur, *An introduction to the trace formula*, in: Harmonic Analysis,
  the Trace Formula, and Shimura Varieties, Clay Math. Proc. 4 (2005),
  registered as `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
  Theorem 7.2, printed p.35 (PDF page 47), and the measures on pp.32–34
  (PDF pages 44–46): the same space on `G(F) \ G(𝔸)` over `i𝔞_P^*`, with
  `dλ` dual to a Haar measure on `𝔞_P` and the Haar measures on `𝔞_P`,
  `𝔞_M^G`, `𝔞_G` and `A_G` chosen compatibly; Theorem 7.2(b) defines the
  transform on smooth compactly supported functions with values in a
  finite-dimensional subspace of the dense subspace `H_P^0`.

## Existing objects used

- From `Langlands.Global.AdelicSpectralTransformSpaces` (see its Markdown):
  `inducedHilbertSpace` (Arthur's `H_P`, the completion of Lapid's `A^2_P`
  in Iwasawa coordinates), `inducedL2Measure`, `inducedRestriction`,
  `IsSquareIntegrableInducedForm`, and the lemmas `ae_spectralMeasure_eq`,
  `ae_smul_spectralMeasure_eq`, `ae_intertwined_zero`, `ae_intertwined_add`
  and `ae_intertwined_smul`.
- `spectralMeasure n`, the measure `(2π)^{-n} dx` on `ℝⁿ`, and
  `parameterCoordinates F G eG`, the coordinates of `𝔞_G = Hom(X^*(G), ℝ)`
  dual to a basis `eG` of `𝔞_G^* = X^*(G) ⊗ ℝ` (module
  `Langlands.Global.AdelicInducedInnerProduct`).
- `relativeParameterSpace p`, the subspace `(𝔞_M^G)^*` of `X^*(P) ⊗ ℝ` of
  the parameters vanishing on `H_P(x)` for every `x ∈ P(𝔸)` with image in
  `A_G` (module `Langlands.Global.AdelicParabolicSpectrum`).
- `realCharacterParameterPullback p`, the pullback `𝔞_G^* → 𝔞_P^*` of real
  character parameters along `p : P → G` (module
  `Langlands.Global.AdelicCharacterParameterPullback`).
- `RestrictionSplitCentre.canonicalSubgroup F G` (the split component
  `A_G`), `characterLog F G` (the map `H_G`), and
  `RestrictionSplitCentre.positiveCentreHaarMeasure F G hG`, the Haar
  measure on `A_G` for which the quotient of Mathlib's Haar measure on
  `G(𝔸)` by counting measure on `G(F)` is the product of it and
  `canonicalMeasure F G` on `[G]` under
  `principalQuotientProductEquiv F G hG`
  (`PrincipalQuotientProductMeasureStatement`, proved as
  `principalQuotientProductMeasure`).
- Mathlib's `Lp`, `PiLp`, `MeasurePreserving` and `Submodule`.

## Definitions

### `IsSplitCentreChart hG eG κ`

For a basis `eG : ℝ^{nG} ≃ 𝔞_G^*` and `κ : ℝ≥0`, the map
`a ↦ parameterCoordinates F G eG (characterLog F G a)` from `A_G` to
`ℝ^{nG}`, which sends `a` to the coordinates of `H_G(a) ∈ 𝔞_G` dual to `eG`,
carries `positiveCentreHaarMeasure` to `κ` times Lebesgue measure. `H_G` is
an isomorphism from `A_G` onto `𝔞_G`, so the image of a Haar measure is a
Haar measure on `ℝ^{nG}`, and for every `eG` there is exactly one such `κ`,
which is positive. With `𝔞_G` carrying the image `κ · dx` of the Haar measure
of `A_G` that splits off `[G]` (Arthur's compatibility of the measures on
`A_G` and `𝔞_G`), the dual measure on `i𝔞_G^*` is `κ⁻¹ • spectralMeasure nG`
in the coordinates `λ = i eG(x)`.

The scalar `κ` is needed when `A_G` is trivial (`nG = 0`, for instance for
semisimple `G`): then no rescaling of `eG` is possible, and `κ` is the total
mass of `positiveCentreHaarMeasure`, which depends on the normalizations of
Mathlib's Haar measures on `G(𝔸)` and on its norm-one subgroup. For
`nG ≥ 1` the chart can be rescaled so that `κ = 1`.

### `IsRelativeParameterChart p eG er e`

For bases `eG` of `𝔞_G^*`, `er : ℝ^m ≃ (𝔞_M^G)^*` and `e : ℝ^n ≃ 𝔞_P^*`,
the map `(y, z) ↦ e⁻¹(er y + p^*(eG z))` from `ℝ^m × ℝ^{nG}` to `ℝⁿ`
preserves Lebesgue measure. The predicate is stated for every `p`; the map
is a linear isomorphism exactly when `p^*` is injective and
`𝔞_P^* = (𝔞_M^G)^* ⊕ p^*(𝔞_G^*)`. Both hold when `G` is connected
reductive and `p` carries a `ParabolicRootPresentation r` (module
`Langlands.Global.AdelicRelativeAmbientParameterProduct`):
`ambientParameterProjection r hG : 𝔞_P^* → 𝔞_G^*` is a left inverse of
`p^*` (`ambientParameterProjection_pullback`), and
`relativeAmbientParameterEquiv r hG` is the linear isomorphism
`(𝔞_M^G)^* × 𝔞_G^* ≅ 𝔞_P^*`, `(x, z) ↦ x + p^* z`. A linear
isomorphism preserves Lebesgue measure exactly when its determinant is
`±1`. Dually, for such `p`, since `(𝔞_M^G)^*` is the annihilator of
`𝔞_G ⊆ 𝔞_P` and `p^*(𝔞_G^*)` restricts to `𝔞_G^*` on `𝔞_G`, Lebesgue
measure on `𝔞_P` in the coordinates dual to `e` is then the measure built
from Lebesgue measure on the subspace `𝔞_G` (coordinates dual to `eG`) and
on the quotient `𝔞_P/𝔞_G = 𝔞_M^G` (coordinates dual to `er`), which is
Arthur's compatibility of the Haar measures on `𝔞_P`, `𝔞_G` and `𝔞_M^G`;
and `spectralMeasure n` on `i𝔞_P^*` is the product of `spectralMeasure m`
on `i(𝔞_M^G)^*` and `spectralMeasure nG` on `i𝔞_G^*`.

### `tendsto_ae_smul_spectralMeasure`, `ae_spectralMeasure_le_smul` (lemmas)

For a map `τ : ℝ^m → ℝ^{m'}` preserving Lebesgue measure and `c ≠ 0`, the
preimage under `τ` of a null set for `c • spectralMeasure m'` is null for
`spectralMeasure m` (`Filter.Tendsto τ` between the almost-everywhere
filters); and every null set of `c • spectralMeasure m` is null for
`spectralMeasure m` (the two measures have the same null sets). They are used in the `Submodule` proofs of
`relativeSymmetricFamilySpace`.

### `relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ`

For a finite family `(P i)_{i ∈ I}` and `κ : ℝ≥0`, the Hilbert space of
families `(F_i)_i` of square-integrable `F_i : ℝ^{m i} → H_{P i}`, where `y`
stands for `λ = i er_i(y) ∈ i(𝔞_{M i}^G)^*`, with
`‖F‖² = ∑ i, (nP i)⁻¹ ∫ ‖F_i(y)‖² dλ(y)` and `dλ = κ • spectralMeasure (m i)`:
the `ℓ²` product (`PiLp 2`) of the spaces
`L²(ℝ^{m i}, ((nP i)⁻¹ * κ) • spectralMeasure (m i); H_{P i})`, with
`H_{P i} = inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i) (β i)`.
This is Getz–Hahn's space (10.22) before the Weyl condition, in the
coordinates `er i` (which enter only through the later definitions). The
definition allows every `κ : ℝ≥0` and `nP i : ℕ`. If `κ = 0`, every
weight `(nP i)⁻¹ * κ` is `0` (also for `nP i = 0`, since `⊤ * 0 = 0`), every
measure is zero and the space is `0`. If `κ ≠ 0` and `nP i = 0`, the weight
is `⊤`, only almost-everywhere zero functions have finite norm, and the
`i`-th factor is `0`. Neither case arises in the intended use: `κ` is
the density of a Haar measure (`IsSplitCentreChart`), hence positive, and
the Weyl count `nP i = ∑ i', |W(𝔞_{M i}, 𝔞_{M i'})|` is positive because it
counts the identity of `W(𝔞_{M i}, 𝔞_{M i})`; the Weyl-compatible
submodule `relativeSymmetricFamilySpace` takes `κ ≠ 0`.

### `IsRelativeSmoothCompactFamily … k v c Φ`

`Φ` is a smooth compactly supported family with values in a
finite-dimensional space of `K`-finite vectors: there are
`v i j ∈ A^2_{P i}` (`j < k i`) and smooth compactly supported
`c i j : ℝ^{m i} → ℂ` with `Φ_i(y)` the class of the restriction of
`∑ j, c i j y • v i j` for almost every `y` with respect to the measure
`((nP i)⁻¹ * κ) • spectralMeasure (m i)` of the `i`-th factor. Since `Φ_i`
is a class for that measure, the condition does not depend on the
representative of `Φ_i`. (If that measure is zero, as for `κ = 0`, the
last condition holds for every `Φ`.) This is the relative-parameter
version of the test functions of Arthur's Theorem 7.2(b), smooth compactly
supported functions with values in a finite-dimensional subspace of
`H_P^0`: it is `IsSmoothCompactFamily` of the module
`Langlands.Global.AdelicSpectralTransformSpaces` with the parameters
`i(𝔞_{M i}^G)^*` in place of `i𝔞_{P i}^*`, except that the last condition
is tested against the measure of the factor rather than
`spectralMeasure (m i)`; for `κ ≠ 0` the two have the same null sets. Such
families are compactly supported in Getz–Hahn's sense: they are the test
families on which the integral (10.24) is evaluated.

### `relativeSymmetricFamilySpace … κ hκ T er τ hτ Mop`

Getz–Hahn's space (10.22) as a `Submodule` of
`relativeSpectralFamilySpace`, for `κ ≠ 0` (`hκ`): the families `Φ` with
`Φ_{i'}(τ i i' t y) = Mop i i' t ((e i)⁻¹(er_i(y))) (Φ_i(y))` for almost
every `y` and every `i, i'` and `t : T i i'`. The definition accepts any
index types and maps. In the intended specialization, `I` indexes the
standard parabolics of one association class, `T i i'` indexes the
distinct Weyl maps `w ∈ W(𝔞_{M i}, 𝔞_{M i'})`, `τ i i' t` is the map `w`
in the relative coordinates (`er_{i'}(τ i i' t y) = w(er_i(y))`), and
`Mop i i' t x` is the intertwining operator `M(w, i e_i(x)) : H_{P i} →
H_{P i'}` on the imaginary axis, evaluated at the point `x` of `ℝ^{n i}`
with `e_i(x) = er_i(y)`, that is at
`λ = i er_i(y) ∈ i(𝔞_{M i}^G)^* ⊆ i𝔞_{P i}^*`.
The condition is Getz–Hahn's `F_{P'}(wλ) = M(w, λ)F_P(λ)` almost
everywhere (the `F_P` are classes of measurable functions). The hypothesis
`hτ` that each `τ i i' t` preserves Lebesgue measure makes the condition
well defined on classes. For Weyl maps it holds when the coordinates `er i`
of associate parabolics are compatible with one Weyl-invariant measure, as
in Arthur's setting.

## Measures and Getz–Hahn's `dλ`

Getz–Hahn do not normalize `dλ` on `i(𝔞_M^G)^*`. The integral (10.24) is
linear in `dλ` and the squared norm (10.22) is linear in `dλ`, so for one
normalization of `dλ` only is the extension of (10.24) an isometry; for
`c · dλ` it is `√c` times an isometry. The measures entering this module
and the published modules it builds on are the following.

- `G(𝔸)` carries Mathlib's Haar measure, `G(F) \ G(𝔸)` its quotient by
  counting measure on `G(F)`, `A_G` the Haar measure
  `positiveCentreHaarMeasure`, and `[G]` the measure `canonicalMeasure`,
  with `G(F) \ G(𝔸) = A_G × [G]` as measure spaces.
- `H_{P i}` carries the inner product of `inducedHilbertSpace`, defined
  with the Haar probability measure `compactHaarProbability` on `K`, a
  measure `μM i` on `M_i(𝔸)` and a weight `β i` on `ℝ^{n i}`, which the
  definitions leave arbitrary. The intended normalizations are: `μM i` is
  Iwasawa compatible with Mathlib's Haar measure on `G(𝔸)`
  (`IsIwasawaCompatibleMeasure`: `∫_{G(𝔸)} f = ∫_K ∫_{M(𝔸)} ∫_{U(𝔸)}
  m^{-2ρ_P} f(umk) du dμM(m) dk`, where `du` is the Haar measure
  `normalizedHaarMeasure` of `U_i(𝔸)`, normalized by
  `vol(U_i(F) \ U_i(𝔸)) = 1`), and `β i` is continuous, compactly supported and nonnegative
  with `∫ β i = 1` for Lebesgue measure on `ℝ^{n i}`, the coordinates of
  `𝔞_{P i}` dual to `e i`. Then the norm of `H_{P i}` is Arthur's norm on
  `H_P` for these measures and Lebesgue measure on `𝔞_{P i}` in the
  coordinates dual to `e i` (Markdown of
  `Langlands.Global.AdelicSpectralTransformSpaces`).
- `dλ` on `i(𝔞_{M i}^G)^*` is `κ • spectralMeasure (m i)` in the
  coordinates `λ = i er_i(y)`, the measure dual to `κ⁻¹` times Lebesgue
  measure on `𝔞_{M i}^G` in the coordinates dual to `er i`.

Under `IsSplitCentreChart hG eG κ` and
`IsRelativeParameterChart (p i) eG (er i) (e i)`, the image under `H_G` of
the Haar measure of `A_G` that splits off `[G]` is `κ` times Lebesgue
measure on `𝔞_G` in the coordinates dual to `eG`, and Lebesgue measure on
`𝔞_{P i}` in the coordinates dual to `e i`, used for `H_{P i}`, is built
from Lebesgue measure on `𝔞_G` and on the quotient
`𝔞_{P i}/𝔞_G = 𝔞_{M i}^G` in the coordinates dual to `eG` and `er i`. So
the quotient of the measure on `𝔞_{P i}` used for `H_{P i}` by the measure
on `𝔞_G` corresponding to the Haar measure of `A_G` used for `[G]` is `κ⁻¹`
times Lebesgue measure on `𝔞_{M i}^G`, and `dλ = κ • spectralMeasure (m i)`
is its dual. This compatible density is the normalization of Getz–Hahn's
`dλ` for which their integral (10.24) extends to an isometry.

Coordinates that need not satisfy the two chart predicates are used with
`κ = 1`, that is, `dλ = spectralMeasure (m i)` in the given coordinates
`er i`. When `m i ≥ 1`, rescaling `er i` changes
`spectralMeasure (m i)` in those coordinates by any positive factor. When
`m i = 0` (the block `P = G`, where `i(𝔞_G^G)^* = {0}`),
`spectralMeasure 0` is the unit point mass in every coordinate system, and
the other normalizations of `dλ` are its positive scalar multiples. Every
normalization that changes all the `dλ` of the family by one factor
`c > 0` is covered by the scaling relation above: the integral (10.24) is
multiplied by `c` and the norm (10.22) by `√c`, so the integral stays a
positive multiple of an isometry.

## Conventions

- `F : Type`, as for `A^2_P`, which uses the canonical split component.
- The coordinates `eG`, `er i` and `e i` are arbitrary bases. The measure
  hypotheses on them are the two chart predicates `IsSplitCentreChart`
  (the density `κ` of the Haar measure of `A_G` in the coordinates dual to
  `eG`) and `IsRelativeParameterChart` (Lebesgue measure in the coordinates
  dual to `e i` is the product of those dual to `er i` and `eG`).
