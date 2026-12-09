# The Harris norm-one group as `⁰G` of `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisClozelZeroGroup`.

The one-place Harris statement `HarrisOnePlaceDiscreteSeriesStatement` (module
`Langlands.Shimura.PEL.HarrisOnePlaceDiscreteSeriesStatement`) is phrased with the matrix data
of the Harris pair: the group `HarrisUnitaryGroup n Unit ()`, its compact subgroup
`harrisUnitaryCompact n Unit ()`, the complex Lie algebra `HarrisUnitaryLieAlgebra n Unit` with
the real form `harrisUnitaryRealForm n Unit ()`, the Harish-Chandra pair
`harrisUnitaryStabilizerPair n Unit ()` and the Lie map `harrisMatrixPlaceLie n Unit ()` from
`𝔤𝔩_n(ℂ)`. The general discrete-series parametrization
`DiscreteSeriesParametrizationStatement R` (module
`Langlands.Representation.RealReductive.DiscreteSeriesParametrizationStatement`) is phrased, for
`R` of inner type with connected `⁰G`, on the real reductive group `S = R.zeroReductive hR` of
`⁰G`: its maximal compact subgroup, its real Lie algebra `𝔤`, the complexification `ℂ ⊗_ℝ 𝔤`
and the centre of its enveloping algebra. This module identifies the two sets of data for

`clozelNoncompactZero n = (clozelNoncompactUnitary n).zeroReductive _`

(module `Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryComplexification`),
the group `⁰G` of the unitary group `U(n - 1, 1)` of the module
`Langlands.Representation.RealReductive.Instances.Unitary`. The identifications are internal to the Library: each one compares
two descriptions of the same matrices.

## General lemmas

- `Langlands.FiniteVectors.isFiniteVector_comp_iff ρ κ hκ v`: for a surjective group
  homomorphism `κ : K' →* K`, a vector `v` is finite for `ρ.comp κ` exactly when it is finite
  for `ρ`. The two orbits of `v` are the same set, so their spans agree.
- `Langlands.Archimedean.HarishChandraPair.IsGKModule.comap h κ hκ hκs φ htan had`: let
  `κ : K' →* K` be continuous and surjective and `φ : L' →ₗ⁅ℂ⁆ L` carry the tangent relation of
  the pair `P'` into that of `P` (`htan`) and intertwine the adjoint actions (`had`). Then a
  `(𝔤, K)`-module `(ρ, π)` for `P` gives the `(𝔤', K')`-module `(ρ.comp κ, π.comp φ)` for `P'`.
  Each of the four clauses of `IsGKModule` is checked directly: finiteness by the previous
  lemma, continuity of the matrix coefficients by composing with `κ`, the derivative clause
  through `htan`, and the covariance clause through `had`.

## The group, its compact subgroup and its Lie algebra

- `harrisClozelZeroEquiv n : HarrisUnitaryGroup n Unit () ≃ₜ* (clozelNoncompactZero n).zeroGroup`:
  the composite of `clozelNoncompactUnitaryZeroGroupEquiv n` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryDiscreteSeries`) with the
  identification of the subgroup `⁰G` of `clozelNoncompactZero n` with the whole group
  (`RealReductiveGroup.zeroReductive_zeroGroup_eq_top` and `topSubgroupEquiv`).
  `coe_harrisClozelZeroEquiv` (simp) records the underlying element.
- `mem_clozelNoncompactZero_maximalCompact g`: an element of `⁰G` of `U(n - 1, 1)` lies in the
  maximal compact subgroup of `clozelNoncompactZero n` exactly when, read in
  `HarrisUnitaryGroup n Unit ()`, it lies in `harrisUnitaryCompact n Unit ()`. The proof uses
  `RealReductiveGroup.zeroReductive_maximalCompact` and
  `harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact`.
- `harrisClozelCompactEquiv n : harrisUnitaryCompact n Unit () ≃ₜ*
  (clozelNoncompactZero n).maximalCompact`, the identity on underlying matrices;
  `coe_harrisClozelCompactEquiv` (simp).
- `harrisClozelLieEquiv n : HarrisUnitaryLieAlgebra n Unit ≃ₗ⁅ℂ⁆
  (clozelNoncompactZero n).complexLieAlgebra`, the inverse of `clozelComplexLieEquiv n`, which
  sends `z ⊗ X` to `z • X` in `Unit → M_n(ℂ)`.
- `harrisUnitaryRealForm_of_mem hX` and `mem_clozelNoncompactZero_lieAlgebra_of_mem hY`: the
  real Lie algebra `𝔤` of `clozelNoncompactZero n` and the real form
  `harrisUnitaryRealForm n Unit ()` are the same set of matrices, `X + σ X = 0` for the
  involution `σ` of the signature `(n - 1, 1)` (`mem_clozelNoncompactZero_lieAlgebra`).
- `harrisClozelLieEquiv_of_mem hY`: for `Y` in the real form, `harrisClozelLieEquiv n Y = 1 ⊗ Y`.
  `harrisClozelLieEquiv_symm_tmul X`: conversely, `(harrisClozelLieEquiv n).symm (1 ⊗ X)` is `X`
  read in `HarrisUnitaryLieAlgebra n Unit`.
- `exp_smul_eq_harrisUnitaryExpCurve X t`: for `X ∈ 𝔤`, the one-parameter subgroup
  `exp (t • X)` of `clozelNoncompactZero n` is the exponential curve
  `harrisUnitaryExpCurve X _ t` of the Harris group. Both are the matrix exponential of `t • X`
  (`coe_toUnits_exp` and `exp_productMatrices_apply`).

## Tangent curves and the adjoint action

- `isPairTangent_harrisClozel hγ`: a curve `γ` in `harrisUnitaryCompact n Unit ()` tangent to
  `X` for the Harris pair gives, through `harrisClozelCompactEquiv`, a curve tangent to
  `harrisClozelLieEquiv n X` for the pair of `clozelNoncompactZero n`. A Harris tangent `X` lies
  in the real form (`mem_harrisUnitaryLieModel_iff`), so `harrisClozelLieEquiv n X = 1 ⊗ X`, and
  the derivative of the matrix curve is the same.
- `clozelComplexLieEquiv_pairAdjoint k x`: `clozelComplexLieEquiv n` carries the adjoint action
  of `k` in the maximal compact subgroup to conjugation by the matrix of `k`.
  `harrisClozelLieEquiv_ad k X` is the same fact for the Harris adjoint action.
- `isGKModule_harrisClozel h`: a `(𝔤, K)`-module `(ρ, dπ)` for the pair of
  `clozelNoncompactZero n` gives the `(𝔤, K)`-module
  `(ρ.comp (harrisClozelCompactEquiv n), dπ.comp (harrisClozelLieEquiv n))` for the Harris pair
  `harrisUnitaryStabilizerPair n Unit ()`. This is `IsGKModule.comap` with the two previous
  facts.

## The centre of the enveloping algebra

- `reindex_eq_conjLieB π X`: reindexing a matrix by a permutation `π` is conjugation by the
  permutation matrix, `ComplexGenericLarge.conjLieB (VermaShifted.permUnit n π)`.
- `harrisClozelLieEquiv_comp_harrisMatrixPlaceLie`: `harrisMatrixPlaceLie n Unit ()`, which
  reindexes by `Fin.revPerm`, followed by `harrisClozelLieEquiv n` is `clozelMatrixLieEquiv`
  after conjugation by the permutation matrix of `Fin.revPerm`.
- `lift_harrisMatrixPlaceLie_center ψ z`: for a representation `ψ` of `ℂ ⊗_ℝ 𝔤` and `z` in the
  centre `VermaGL.center n` of `U(𝔤𝔩_n(ℂ))`, the action of `z` through
  `harrisMatrixPlaceLie n Unit ()` and `harrisClozelLieEquiv n` is the action of
  `clozelCenterEquiv z`. Conjugation by a permutation matrix fixes the centre
  (`VermaShifted.envMap_conjLieB_permUnit`), so the reindexing disappears, and the rest is
  `lift_comp_map_clozelMatrixLieEquiv`. This is how the infinitesimal-character condition of the
  one-place Harris statement, written with `harrisMatrixPlaceLie`, becomes a condition on the
  centre of the enveloping algebra of `ℂ ⊗_ℝ 𝔤`.
