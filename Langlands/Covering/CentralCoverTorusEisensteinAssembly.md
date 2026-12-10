# Smooth torus Eisenstein continuation from compact-finite sections

Let `π : E → G(𝔸)` be a finite central covering with rational lift `σ`, `P` a
parabolic subgroup with split torus Levi data, `K` a maximal compact subgroup
of `G(𝔸)` in Iwasawa position for `P`, and `(H, χ)` inducing data. The smooth
torus sections `coverSmoothTorusSections` of
`Langlands.Covering.CentralCoverSmoothEisensteinStatements` are the smooth
automorphic functions on `E` induced from `χ`; the finite level may vary with the
section. The compact-finite ones, `coverCompactFiniteTorusSections` of
`Langlands.Covering.CentralCoverTorusCommonDomainStatement`, are in addition
finite under the preimage `B ⊆ E` of the archimedean part `K∞` of `K`.

This module deduces a meromorphic continuation of the Eisenstein series of all
smooth torus sections with one common domain of holomorphy `D` from two inputs:

- for each smooth section `φ`, a continuation `c₁(φ)` with its own domain
  `D₁(φ)`, locally a meromorphic family in spaces of uniform moderate growth,
  with center-finite values;
- for the compact-finite sections, continuations with one common domain `D`
  (`CoverSmoothEisensteinMeromorphicContinuationFor` on
  `coverCompactFiniteTorusSections`).

The idea is that a smooth section is determined by its `K∞`-isotypic averages
`A_τ φ = ∫_B w_τ(k) φ(· k) dk`, which are compact-finite. At `λ ∈ D` the
continued value of the Eisenstein series of `φ` is the continuous function
whose isotypic averages are the continued values for the `A_τ φ`.

## Averages

Here `B` is a compact subgroup of a topological group `E`.

- `coverRightCompactKernelAverage_sub`: the compact average of a difference of
  continuous functions is the difference of the averages.
- `eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq`: two
  continuous functions on `E` with the same averages against all isotypic
  weights `isotypicWeight τ` of continuous matrix representations `τ` of `B`
  (`Langlands.Representation.Archimedean.CompactIsotypicProjection`), for a
  left-invariant probability measure positive on open sets, are equal. This
  is `eq_zero_of_continuous_of_forall_compactAverage_isotypicWeight_eq_zero`
  of `Langlands.Covering.CentralCoverUniformGrowthCompactObservation` applied
  to the difference.

## Assembly

- `exists_coverTorusEisensteinContinuation`: under the two inputs above there
  are `E'` and one set `D` such that for every smooth torus section `φ`:
  `E'(φ)` continues the Eisenstein series of `φ` with domain of holomorphy
  `D`; its values at points of `D` lie in spaces of uniform moderate growth
  of finite level; it is locally a meromorphic family in such spaces with
  domain of holomorphy `D`, in every linear coordinate system; and its values
  are center-finite on `D ∩ D₁` for some `D₁` open and dense in
  coordinates.

Proof. Let `D` and `E₂` be the common domain and continuation for the
compact-finite sections. Take `B = π⁻¹(K∞)` (`infiniteSubgroupPreimage`),
compact by `isCompact_infiniteSubgroupPreimage` of
`Langlands.Covering.CentralCoverCompactProfiles` since `K∞` is a maximal compact
subgroup (`isMaximalCompact_comap_ofInfinite` of
`Langlands.Global.AdelicMaximalCompactFactors`), with normalized Haar measure.
Since `π(B) ⊆ K`, the isotypic averages `A_τ φ` of a smooth torus section are
compact-finite torus sections
(`coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections` of
`Langlands.Covering.CentralCoverCompactAverageSmooth`).

1. Define `E'(φ)(λ)`, for `λ ∈ D`, as the continuous function `u` with
   `A_τ u = E₂(A_τ φ)(λ)` for all `τ` if one exists; it is unique by the
   lemma above. For `λ ∉ D` put `E'(φ)(λ) = c₁(φ)(λ)`.
2. Local germs. Near a point of a coordinate chart, take the germ `f₁` of
   `c₁(φ)` in a space `UniformGrowthFrechetSpace … R L`. The forms
   `w ↦ A_τ w (x)` are continuous on this space and separate its points
   (`exists_compactAverageCLM`, `eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero`
   of `Langlands.Covering.CentralCoverUniformGrowthCompactObservation`). Their
   values on `f₁` agree, on `D₁(φ) ∩ D`, with the functions
   `λ ↦ E₂(A_τ φ)(λ)(x)`, which are holomorphic on `D`
   (`coverRightCompactKernelAverage_continuation_eq_of_mem` of
   `Langlands.Covering.CentralCoverTorusEisensteinExtension`). The space has the
   Taylor property of `coverUniformGrowthTaylor`
   (`Langlands.Covering.CentralCoverUniformGrowthTaylor`), so
   `Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations`
   (`Langlands.Analysis.WeakHolomorphicRemovableSingularity`) gives a
   meromorphic germ `f'` with domain of holomorphy `D`, equal to `f₁` on
   `D₁(φ) ∩ D`, whose observations are the functions `E₂(A_τ φ)(λ)(x)` on `D`.
   By uniqueness in step 1, the underlying function of `f'(s)` is `E'(φ)(e s)`
   on `D`.
3. Meromorphy in coordinates of `λ ↦ E'(φ)(λ)(g)` follows from the germs
   (`isMeromorphicInCoordinatesOn_of_frechetGerms`).
4. Agreement with the Eisenstein series for `λ` regular beyond the thresholds
   of `c₁(φ)` and of the holomorphy region of the series
   (`exists_regular_differentiableOn_eisensteinSeries` of
   `Langlands.Covering.CentralCoverEisensteinCompactAverage`): outside `D`
   it is the agreement of `c₁(φ)`. At `λ ∈ D`, on the open set `T` of regular
   points of `D` in the chart, the value at `g` of the germ `f'` and the
   Eisenstein series at `g` are continuous; they agree on the part of `T` in
   `D₁(φ)`, which is dense in `T`; hence they agree on `T`.
5. Values in spaces of uniform moderate growth: the germ `f'` at the point.
6. Center-finiteness on `D ∩ D₁(φ)`: there `E'(φ)(λ) = c₁(φ)(λ)` by step 2,
   which is center-finite by hypothesis; `D₁(φ)` is open and dense in
   coordinates since `c₁(φ)` is a meromorphic continuation.
