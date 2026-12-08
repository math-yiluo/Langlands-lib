# Induced maps as maps of `(𝔤, K)`-modules

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.StageGK`, namespace
`Langlands.NormalizedIntertwining.Archimedean.Stages`. `F = ℝ` or `ℂ` (any `RCLike` field),
`K = unitaryCompact F N`.

This module translates between the two pictures of maps between block inductions. In one, a map
of `(𝔤, K)`-modules is an element of `HarishChandraPair.coefficientIntertwiners` between
`inducedRep`/`inducedLie` (an `InducedMap`). In the other, a linear map acts on functions on
`GL_N(F)` and commutes with right translations and right derivatives. The induced maps
`stageMap C z L` of `StageInduction.md` live in the second picture.

## Maps of `(𝔤, K)`-modules on functions

- `kFinite_rightTranslation_mem`, `kFinite_rightDerivative_mem`: the `K`-finite functions of
  `I(π, s)` are stable under right translation by `K` and under right derivatives.
- `inducedMap_rightTranslation`, `inducedMap_rightDerivative`: an `InducedMap` `A` commutes, on
  functions, with right translation by elements of `K` and with right derivatives. This unfolds
  the two conditions of `coefficientIntertwiners` through `kFiniteRep_apply_coe` and
  `kFiniteLie_one_tmul_apply_coe`.
- `inducedMapExtend A`: a linear map on all functions `GL_N(F) → ℂ` that agrees with `A` on the
  `K`-finite functions of `I(π, s)` (`LeviTensor.extendLinear`). `inducedMapExtend_apply`,
  `inducedMapExtend_mem`, `inducedMapExtend_rightTranslation` and
  `inducedMapExtend_rightDerivative` record its values, its range and its equivariance on
  those functions.

## Induced maps of `(𝔤, K)`-modules

- `stageMap_rightDerivative_of_kFinite`: let `V` be a space of smooth functions, stable under
  `K` and right derivatives and left invariant under the unipotent radical of `C`, whose
  `K`-finite functions have slices at unitary points in the span of products of spaces `Z_i`.
  Let the maps `T_i` be smooth on `Z_i` and commute with right translation by `K_i` and with
  right derivatives. Then `stageMap C z (⊗_i T_i)` commutes with right derivatives on the
  `K`-finite functions of `V`. The proof applies `rightDerivative_stageMap_tensorMap` to the
  finite-dimensional space of slices at `1` of the `K`-translates of `f`.
- `stageMap_mem_coefficientIntertwiners`: if moreover `stageMap C z (⊗_i T_i)` sends the
  `K`-finite functions of `V₁` into those of a second such space `V₂`, its restriction is a map
  of `(𝔤, K)`-modules between `kFiniteRep`/`kFiniteLie` of `V₁` and `V₂`. Compatibility with `K`
  is `stageMap_mul_compact`, and compatibility with derivatives is the previous item
  (`LeviTensor.restrict_mem_coefficientIntertwiners`).

## Source

Mœglin–Waldspurger (1989), Chapter I, use induced maps of `(𝔤, K)`-modules throughout. This
module supplies the translation needed for the block induction of `Archimedean/Basic.lean`.
