# Blocks of matrix coefficients

This module builds blocks (`Block F n`, module `Basic`) of `GL_n(F)`, `F = ℝ` or `ℂ`, out of
Banach representations. It is the standard passage from a representation to a space of
functions on the group: a vector `v` goes to its matrix coefficient `g ↦ ℓ(R(g) v)` for a
fixed continuous functional `ℓ`. The module is internal to the Library. It combines the
smooth-vector calculus of `SmoothDerivative`, the growth bound of `BanachModerateGrowth` and the
smooth Hilbert globalizations of `SmoothHilbert` and `HilbertGlobalizationStatement`.
Declarations are in `Langlands.NormalizedIntertwining.Archimedean`.

## Coefficients of smooth vectors

Fix a representation `R : GL_n(F) →* (H →L[ℂ] H)` on a complex normed space `H` and a functional
`ℓ : H →L[ℂ] ℂ`.

- `coefficientMap R ℓ` is the linear map from the smooth vectors
  `DerivativeSmoothVectors (matrixModel F n) R` to functions on `GL_n(F)` that sends `v` to
  `g ↦ ℓ(R(g) v)`.
- `contMDiff_coefficientMap`: coefficients of smooth vectors are smooth. The orbit map of a smooth
  vector is smooth, and `ℓ` is continuous linear.
- `rightTranslation_coefficientMap`: right translation by `g` of the coefficient of `v` is the
  coefficient of `R(g) v`. `rightDerivative_coefficientMap`: the right derivative along `X` of
  the coefficient of `v` is the coefficient of the derived vector. This follows from
  `apply_lieDerivative`, since `ℓ` commutes with differentiation.
- `exists_norm_coefficientMap_le`: if `H` is complete and `R` is jointly continuous
  (`IsContinuousRepresentation R`), then `‖ℓ(R(g) v)‖ ≤ ‖ℓ‖ C ‖w‖ · unitHeight(g)^d`, where `w`
  is the vector of `H` underlying `v`. The
  constants `C, d` come from `exists_norm_le_unitHeight_pow`, which bounds `‖R(g)‖`.
- `coefficientBlock R ℓ hR` is the block whose space is the range of `coefficientMap R ℓ`. The
  four block axioms (smoothness, stability under right translation and right derivatives,
  moderate growth) are the four facts above.
- `coefficientMap_injective`: if `R` is topologically irreducible and `ℓ ≠ 0`, the coefficient
  map is injective. The vectors `u` with `ℓ(R(g) u) = 0` for all `g` form a closed `R`-stable
  subspace `W`. It is not all of `H`, because `ℓ` (the case `g = 1`) is nonzero. So `W = 0`, and
  a smooth vector with zero coefficient is zero.

## `K`-finite coefficients

- `isFiniteVector_comp_toUnits_iff`: for a representation `ρ` of `GL_n(F)`, a vector is finite
  for `ρ ∘ Unitary.toUnits` (the action of the matrix unitary group `O(n)` or `U(n)`) exactly
  when it lies in `kFiniteVectors ρ (unitaryCompact F n)`. The two orbit spans are the same
  set of translates.
- `coefficientIntertwining` packages `coefficientMap` as an intertwiner from the compact action
  on smooth vectors (`smoothHilbertCompactRepresentation`) to right translation.
- `mem_smoothHilbertKFinite_iff`: if the coefficient map is injective, a smooth vector is
  compact-finite (`smoothHilbertKFinite`) exactly when its coefficient is a `K`-finite
  function. Injectivity identifies the two orbit spans.

## From a smooth Hilbert globalization to a block

`exists_block_of_isSmoothHilbertGlobalization`: let `R` on a Hilbert space be a smooth Hilbert
globalization of a `(𝔤, K)`-module `(ρ, π)` along `e`
(`IsSmoothHilbertGlobalization F n R ρ π e`). Then some block `J` of `GL_n(F)` has a bijective
map `T` from `(ρ, π)` onto its `(𝔤, K)`-module `J.KFinite` that intertwines the actions of `K`
and of the complexified Lie algebra (`HarishChandraPair.coefficientIntertwiners`).

Proof. `R` is topologically irreducible, so `H ≠ 0`, and a nonzero vector gives a functional
`ℓ` of norm one (`exists_dual_vector`). Take `J = coefficientBlock R ℓ`. `T` sends `v` to the
coefficient of the smooth vector `e(v)`. That coefficient is `K`-finite by
`mem_smoothHilbertKFinite_iff`, so it lies in `J.KFinite`.

- Compatibility with `K` and with `1 ⊗ X` follows from the compact and Lie compatibilities of the
  globalization together with `rightTranslation_coefficientMap` and
  `rightDerivative_coefficientMap`. A general `z ⊗ X` reduces to `z • (1 ⊗ X)`, and sums are
  handled by `TensorProduct.inductionOn`.
- Injectivity comes from `coefficientMap_injective` and the injectivity of `e`.
- Surjectivity: a `K`-finite coefficient `ℓ(R(·) u)` has `u` compact-finite by
  `mem_smoothHilbertKFinite_iff`, so `u` is the image under `e` of some vector.

## Transfer along bijective intertwiners

For `(𝔤, K)`-modules over a group `K` and a complex Lie algebra `L`:

- `isIrreducibleGKModule_of_bijective`: irreducibility passes along a bijective intertwiner `T`.
  The preimage of a stable subspace `U` is stable, so it is `0` or everything, and
  `U = T(T⁻¹ U)` because `T` is surjective.
- `isAdmissibleGKModule_of_bijective`: admissibility passes along `T`. The inverse
  `T⁻¹` is an injective `K`-intertwiner, and `IsAdmissibleGKModule.of_injective` applies.
- `LeviTensor.symm_mem_coefficientIntertwiners`: the inverse of an intertwining linear equivalence is
  intertwining.
