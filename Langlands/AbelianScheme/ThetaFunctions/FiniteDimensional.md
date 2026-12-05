# Spaces of theta functions are finite dimensional

Module `Langlands.AbelianScheme.ThetaFunctions.FiniteDimensional`, namespace
`Langlands.AbelianScheme` (the first two results) and `Langlands.AbelianScheme.ThetaForm` (the
rest).

`Λ` is a `ℤ`-submodule of `Fin d → ℂ` and `H : ThetaForm Λ` (module
`Langlands.AbelianScheme.ThetaFunctions.Basic`). The main results assume that `Λ` is a
discrete full lattice (`DiscreteTopology Λ`, `IsZLattice ℝ Λ`).

## Definitions

- `H.weight f z = ‖f z‖ exp (-π/2 Re H(z, z))`.
- `H.jet k`: the complex linear map from `H.thetaSpace` sending `f` to the family of numbers
  `iteratedFDeriv ℂ m f 0 (e_{r 0}, …, e_{r (m-1)})` for `m < k` and `r : Fin m → Fin d`, where
  `e_j` is the `j`-th standard basis vector.

## Results

- `norm_le_mul_norm_pow_of_iteratedFDeriv_eq_zero` (**Schwarz's lemma of order `k` on a complex
  line**): let `f : ℂ^d → ℂ` be entire, `v ∈ ℂ^d`, and suppose that
  `iteratedFDeriv ℂ m f 0 (v, …, v) = 0` for all `m < k` and all `v`, and that
  `‖f (μ • v)‖ ≤ M` for `‖μ‖ = 1`. Then `‖f (μ • v)‖ ≤ M ‖μ‖^k` for `‖μ‖ ≤ 1`.
- `exists_forall_exists_norm_le_add_mem`: there is `R` such that every `z` is `y + u` with
  `‖y‖ ≤ R` and `u ∈ Λ`.
- `norm_factor`: `‖H.factor u z‖ = exp (π Re H(z, u) + π/2 Re H(u, u))`.
- `weight_add`: for a theta function `f` of `H` and `u ∈ Λ`,
  `H.weight f (z + u) = H.weight f z`. Also `weight_nonneg`, `continuous_weight`, and
  `norm_eq_weight_mul`: `‖f z‖ = H.weight f z * exp (π/2 Re H(z, z))`.
- `exists_eq_zero_of_iteratedFDeriv_eq_zero`: there is `k`, depending only on `H` and `Λ`, such
  that every theta function `f` of `H` with `iteratedFDeriv ℂ m f 0 (v, …, v) = 0` for all
  `m < k` and all `v` is zero.
- `finiteDimensional_thetaSpace`: `H.thetaSpace` is a finite-dimensional complex vector space.

## Proofs

- Schwarz's lemma: the function `g(μ) = f (μ • v)` of one variable is entire, and its Taylor
  coefficients at `0` are `iteratedFDeriv ℂ m f 0 (v, …, v) / m!`
  (`ContinuousLinearMap.iteratedFDeriv_comp_right` for the map `μ ↦ μ • v`; `f` is `C^m` by
  `contDiff_of_differentiable`, module `Langlands.Analysis.SeveralComplex.EntireIdentity`).
  So `g` is the sum of its Taylor series (`Complex.hasSum_taylorSeries_of_entire`) with vanishing
  coefficients below order `k`, and `norm_le_mul_norm_pow_of_hasSum` (module
  `Langlands.Analysis.SeveralComplex.HigherOrderSchwarz`) gives the bound.
- Fundamental domain: for a `ℤ`-basis `b` of `Λ`, viewed as a real basis of `ℂ^d`
  (`Basis.ofZLatticeBasis`), write `z = ZSpan.fract b z + ZSpan.floor b z`; the fundamental
  domain is bounded (`ZSpan.fundamentalDomain_isBounded`).
- Periodicity of the weight: `‖f (z + u)‖ = ‖H.factor u z‖ ‖f z‖`, and
  `Re H(z + u, z + u) = Re H(z, z) + 2 Re H(z, u) + Re H(u, u)` because `Re H` is symmetric.
- Vanishing. Let `C` bound `H` (`‖H x y‖ ≤ C ‖x‖ ‖y‖`), let `R` be as above, put
  `K = exp (2 π C R²)`, and choose `k` with `K 2^{-k} ≤ 1/2`. For a theta function `f` with
  vanishing jets of order `< k`, the weight is periodic and continuous, hence bounded by its
  values on the closed ball of radius `R`; let `S` be its supremum. For `‖y‖ ≤ R` and
  `‖μ‖ = 1`, the point `x = 2 μ y` has `‖x‖ ≤ 2R`, so
  `‖f x‖ ≤ S exp (π/2 Re H(x, x)) ≤ S K`. Schwarz's lemma on the line through `2y` at
  `μ = 1/2` gives `‖f y‖ ≤ S K 2^{-k}`, and the weight at `y` is at most `‖f y‖` because
  `Re H(y, y) ≥ 0`. By periodicity the weight is everywhere at most `S K 2^{-k} ≤ S / 2`, so
  `S ≤ S / 2`, `S = 0`, and `f = 0`.
- Finite dimension: `jet k` is linear because iterated derivatives of `C^m` functions are
  additive and homogeneous (`iteratedFDeriv_add_apply`, `iteratedFDeriv_const_smul_apply`). It
  is injective: if `jet k f = 0`, each `iteratedFDeriv ℂ m f 0` with `m < k` is a continuous
  multilinear map vanishing on all tuples of standard basis vectors, hence zero
  (`Basis.ext_multilinear`), and the previous item gives `f = 0`. The target of `jet k` is
  finite dimensional, so `H.thetaSpace` is too (`FiniteDimensional.of_injective`).

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970, Chapter I, §3. Mumford computes the dimension of
the space of theta functions for `(H, α)` with `H` positive definite (it is `√(det E)`), which
in particular makes it finite, and the proof of the theorem of Lefschetz (printed p. 30) uses a
basis `θ₀, …, θ_d` of it. This module proves only finiteness, by the Schwarz-lemma argument
above, which is the standard proof that sections of a line bundle on a compact complex manifold
form a finite-dimensional space, carried out with the periodic weight in place of a hermitian
metric on the bundle.
