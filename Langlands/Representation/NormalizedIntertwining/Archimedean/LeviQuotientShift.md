# Levi quotients and their flat identifications

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientShift`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `B` a block shape of `N` with `m` blocks, `π` blocks
of `B` and `π̃` blocks of the singleton shape `singletons N`. For `s ∈ ℂ^m` write
`s̃ = singletonParameter B s` (`s̃_p = s_i` for the coordinates `p` of block `i`, module
`TransferCombinatorics`). Let `Q = leviDistributionTransform B D c ν` be the Levi product
transform of words `D i j`, coefficients `c i j` and measures `ν i j` on `K_{n_i}` (module
`LeviTransformFlat`).

The parabolic induction of distributional quotients (`InducedDistributionQuotientFor F`, module
`InducedDistributionQuotient`) makes such a `Q` a quotient map from the `K`-finite principal series
`I(π̃, s̃)_K` onto `I(π, s)_K`. This module records that property as a structure, and derives from
it the maps of `(𝔤, K)`-modules and the flat identifications on the side of `π` that a transfer of
presentations from `π̃` to `π` uses.

## Main definitions

- `IsLeviQuotient B π π̃ D c ν`: the measures `ν i j` are finite, every letter of every word
  `D i j` is skew-Hermitian, and for every `s`:
  - `Q` maps `I(π̃, s̃)_K` into `I(π, s)_K`;
  - `R(X)(Q f) = Q(R(X) f)` for `f ∈ I(π̃, s̃)_K` and `X ∈ 𝔤𝔩_N(F)`;
  - `Q` maps `I(π̃, s̃)_K` onto `I(π, s)_K`.
  These are the conclusions of `InducedDistributionQuotientFor F` together with two of its
  hypotheses.
- `IsLeviQuotient.toLinearMap hQ s u hu : I(π̃, u)_K →ₗ I(π, s)_K` for `u = s̃`. It is `Q` on
  underlying functions (`toLinearMap_apply_coe`). The parameter `u` is any parameter equal to `s̃`,
  so that sources written with propositionally equal parameters need no cast.
- `IsLeviQuotient.toInducedMap hQ s u hu : InducedMap π̃ u π s`, the same map as a map of
  `(𝔤, K)`-modules.
- `IsLeviQuotient.shift hQ χ̃ hχ̃ hχ̃mem s t : I(π, s)_K →ₗ I(π, t)_K`, `f ↦ h_{t - s} f`, for
  the block flat weight `h = blockFlatWeight F B` (module `BlockFlatWeight`). Here `π̃` consists of
  character blocks: `χ̃_p` are characters of `GL_1(F)` with `v(g) = χ̃_p(g) v(1)` for all `v` in
  the block `p` and `χ̃_p` in that block (`hχ̃`, `hχ̃mem`).

## Main statements

- `singletonParameter_add`, `_sub`, `_zero`: refining parameters is linear.
- `blockFlatWeight_flat B t f`: `h_t f = h̃_{t̃} f` for the Borel flat weight `h̃`
  (`borelFlatWeight`).
- `smooth_of_mem_inducedKFinite`: elements of `inducedKFinite π s` are smooth.
- `toLinearMap_surjective`, `toLinearMap_inducedRep`, `toLinearMap_inducedLie`: the linear map is
  onto and commutes with `K` and with the right derivatives `1 ⊗ X`.
- `flat_mem hQ χ̃ hχ̃ hχ̃mem t hf`: if `f ∈ I(π, s)_K` then `h_t f ∈ I(π, s + t)_K`.
- `compactRestriction_shift`, `shift_shift`, `shift_self`: the shifts do not change compact
  pictures, compose additively and are the identity for `t = s`.
- `toLinearMap_shift hQ χ̃ hχ̃ hχ̃mem s t f`: `Q` intertwines the flat identifications of the
  principal series `I(π̃, ·)` (`FlatWeight.shift` of `borelFlatWeight`, module
  `PrincipalSeriesKPicture`) with those of `I(π, ·)`.

## Proofs

`toLinearMap` is additive and homogeneous by `leviDistributionTransform_add` and
`leviDistributionTransform_smul`; it commutes with `K` because `Q` commutes with right
translations (`leviDistributionTransform_rightTranslation`). The right derivatives of the
`(𝔤, K)`-modules act by `rightDerivative` (`kFiniteLie_one_tmul_apply_coe`), so the field
`rightDerivative` of the structure gives `toLinearMap_inducedLie`. Then
`mem_coefficientIntertwiners_of_real` (module `PrincipalSeriesContinuation`) makes it a map of
`(𝔤, K)`-modules.

`flat_mem`: write `f = Q f'` with `f' ∈ I(π̃, s̃)_K` (surjectivity). By
`leviDistributionTransform_flat` (the letters are skew-Hermitian) and `blockFlatWeight_flat`,
`h_t (Q f') = Q(h_t f') = Q(h̃_{t̃} f')`. Since `π̃` consists of character blocks,
`h̃_{t̃} f' ∈ I(π̃, s̃ + t̃)_K` (`FlatWeight.flat_mem_inducedKFinite`), and `s̃ + t̃` is the
refinement of `s + t`. Hence `Q(h̃_{t̃} f') ∈ I(π, s + t)_K`.

`compactRestriction_shift`: the proof of the same statement for character blocks in
`PrincipalSeriesKPicture`. At `g = m k` with `m` in the block Levi and `k ∈ K`, the weight
`h_{t - s}(m k)` is `leviPower (t - s) m` (`apply_mul_left_levi`, `apply_compact`). This factor
cancels against `inducingCharacter B t m = inducingCharacter B s m · leviPower (t - s) m`
(`inducingCharacter_add`). `shift_shift` and `shift_self` follow from
`h_a (h_b f) = h_{a+b} f` and `h_0 f = f` (`flat_flat`, `flat_zero`).

`toLinearMap_shift`: on underlying functions both sides are `Q(h̃_{t̃ - s̃} f)` and
`h_{t - s}(Q f)`. These agree by `t̃ - s̃ = (t - s)~`, `blockFlatWeight_flat` and
`leviDistributionTransform_flat`.
