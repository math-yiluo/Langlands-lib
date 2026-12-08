# Induction in stages for archimedean block induction: right derivatives

This file, in the namespace `Langlands.NormalizedIntertwining.Archimedean.Stages`, proves that
the induced map `stageMap C z L` of `StageInduction.lean` commutes with the right derivatives
`R(X)` along real matrix directions `X` (the Library's `rightDerivative (matrixModel F N) X`),
`F = ℝ` or `ℂ` (any `RCLike` field). Together with the compact equivariance
`stageMap_mul_compact` of `StageInduction.lean` this is the compatibility of induction in stages
with the action of `(𝔤, K)`. Its hypotheses hold for the `K`-finite functions of a block
induction when `L = ⊗_i T_i` is built from maps `T_i` that commute with right derivatives
(`rightDerivative_stageMap_tensorMap`).

Notation: `C` is a block shape with block sizes `n_1, …, n_c`, `M_C = ∏_i GL_{n_i}(F)` its block
Levi (`C.Levi F`), `ι` the block-diagonal embedding `C.leviEmbedding F`, `χ = χ_{C,z}` the
inducing character `inducingCharacter C z`, `leviExtension C H` the extension of a function `H`
on `M_C` to matrices through the diagonal blocks and `IsLeviSmooth C H` the smoothness of that
extension on the open set `leviOpen C` of matrices with invertible diagonal blocks (both from
`StageSmooth.lean`).

## Diagonal blocks and the extension to matrices

- `diagBlock_leviEmbedding_mul`: the `i`-th diagonal block of `ι(m) y` is `m_i` times the
  `i`-th diagonal block of `y`. Hence `ι(m) ∈ leviOpen C` (`leviEmbedding_mem_leviOpen`,
  `one_mem_leviOpen`), `leviExtension C H (ι(m)) = H(m)` (`leviExtension_leviEmbedding`,
  `leviExtension_one`), and `leviExtension C H (ι(m) y)` is the extension of the translate
  `m' ↦ H(m m')` evaluated at `y` (`leviExtension_leviEmbedding_mul`).
- The extension is compatible with sums, products, scalar multiples and finite linear
  combinations (`leviExtension_add`, `leviExtension_mul`, `leviExtension_const_mul`,
  `leviExtension_sum`), and `leviExtension C χ (ι(m) y) = χ(m) · leviExtension C χ y`
  (`leviExtension_inducingCharacter_leviEmbedding_mul`; `χ(1) = 1` is
  `inducingCharacter_one`).
- `IsLeviSmooth.differentiableAt`, `differentiableAt_leviExtension_leviEmbedding_mul`: for `H`
  smooth on the block Levi, its extension is differentiable at every point of `leviOpen C`, and
  `y ↦ leviExtension C H (ι(m) y)` is differentiable at `y = 1`.
- `diagBlockCLM C i` is `diagBlock C i` as a continuous real linear map
  (`diagBlockCLM_apply`); `diagBlock_one`: the diagonal blocks of the identity are identities.

## Derivatives on the block Levi

`leviDeriv C E H` is the function `m ↦ d/dy leviExtension C H (ι(m) y)` at `y = 1` applied to
the matrix `E`: the derivative of `H` at `m` along `E`. Since `leviExtension C H (ι(m) y)` only
depends on the diagonal blocks of `y`, only the diagonal blocks `E_ii` of `E` enter: for
`H(m) = ∏_i v_i(m_i)` this is the Leibniz rule below.

- `leviDeriv_sum`, `leviDeriv_add`, `leviDeriv_smul`, `leviDeriv_zero`: `leviDeriv C E` is
  linear on smooth functions.
- `leviDeriv_inducingCharacter_mul`: the product rule for `χ · H` with `H` smooth,
  `leviDeriv C E (χ · H)(m) = χ(m) (dχ(E) H(m) + leviDeriv C E H (m))`, where
  `dχ(E)` is the derivative of `leviExtension C χ` at `1` applied to `E`.
- `leviExtension_prod_leviEmbedding_mul`, `leviDeriv_prod` (**Leibniz rule**): for smooth
  functions `v_i` on `GL_{n_i}(F)`,
  `leviDeriv C E (m ↦ ∏_i v_i(m_i))(m) = Σ_i (∏_{j ≠ i} v_j(m_j)) · (R(E_ii) v_i)(m_i)`,
  where `E_ii = diagBlock C i E` and `R` is the right derivative on `GL_{n_i}(F)`.

## The local factorization at the identity

- `exists_parabolic_unitary_of_factor`: if an invertible `y` is `p κ` with `p` upper
  triangular and `κ` unitary, then `p` is an element of the upper block parabolic and `κ` an
  element of the unitary group.
- `apply_parabolic_mul_of_unipotent`: if `f` is left invariant under the unipotent radical of
  the upper block parabolic, then `f(q k) = χ(m_q) · (slice C z f k)(m_q)` for `q` in the
  parabolic with Levi component `m_q` (decompose `q = u ι(m_q)` with the Library's
  `BlockShape.decomposition`).
- `fderiv_sum_mul_leviExtension`: for functions `c_a` differentiable at `1`, smooth `H_a` on
  the block Levi and a map `p` with `p(1) = 1` and derivative `upperPart` at `1` (the factor of
  `exists_local_iwasawa_one` in `LocalIwasawa.lean`), the derivative at `1` of
  `y ↦ Σ_a c_a(y) · leviExtension C H_a (ι(m) p(y))` along `Y` is
  `Σ_a (dc_a(Y) H_a(m) + c_a(1) · leviDeriv C (upperPart Y) H_a (m))` (chain and product
  rules).

## The derivative of the induced map

- `IsSliceEquivariant.mul_right`: `IsSliceEquivariant C z L` is preserved by right translation
  by a unitary element.
- `rightDerivative_stageMap_parabolic`: let `f` be smooth, left invariant under the unipotent
  radical, with `IsSliceEquivariant C z L f` and `IsSliceEquivariant C z L (R(Y) f)`, let `W`
  be a finite-dimensional space of smooth functions on `M_C` containing the slices
  `slice C z f κ` at all unitary `κ`, with `L(w)` smooth for `w ∈ W`, and assume
  `L(leviDeriv C (upperPart Y) w₁) = leviDeriv C (upperPart Y) (L w₁)` for the slice `w₁` of `f`
  at `1`. Then `R(Y) (stageMap C z L f) (q) = stageMap C z L (R(Y) f) (q)` for every `q` in the
  upper block parabolic.
- `rightDerivative_stageMap`: under the same hypotheses with the last one assumed for the
  slices at all unitary points and all directions,
  `R(X) (stageMap C z L f) = stageMap C z L (R(X) f)` as functions on `GL_N(F)`.

Proof of `rightDerivative_stageMap_parabolic`. The Library's `exists_interp` gives points
`x_a ∈ M_C` and `u_a ∈ W` with `w = Σ_a w(x_a) u_a` for `w ∈ W`. Take the factorization
`y = p(y) κ(y)` of `exists_local_iwasawa_one`, valid near `y = 1`, with `p(1) = κ(1) = 1`,
`p` upper triangular with derivative `upperPart` at `1`, `κ` unitary; put
`c_a(y) = χ(x_a)⁻¹ f(ι(x_a) κ(y))`, so that `slice C z f κ(y) = Σ_a c_a(y) u_a`. For `y` near
`1`, `stageMap_apply` and `apply_parabolic_mul_of_unipotent` give

- `stageMap C z L f (q y) = Σ_a c_a(y) · (χ · L u_a)(m_q m_{p(y)})`,
- `f(ι(m) y) = Σ_a c_a(y) · (χ · u_a)(m m_{p(y)})`,

and `(χ · H)(m m_{p(y)}) = leviExtension C (χ · H) (ι(m) p(y))`. Differentiating at `y = 1`
along `Y` with `fderiv_sum_mul_leviExtension` (the Library's `rightDerivative_eq_fderiv_mul_left`
expresses `R(Y)` as such a derivative) and writing `E = upperPart Y`,
`w₁ = slice C z f 1 = Σ_a c_a(1) u_a`, the product rule gives

- `slice C z (R(Y) f) 1 = Σ_a dc_a(Y) u_a + dχ(E) w₁ + leviDeriv C E w₁`,
- `R(Y) (stageMap C z L f)(q) = χ(m_q) (Σ_a dc_a(Y) L(u_a)(m_q) + dχ(E) L(w₁)(m_q)
  + leviDeriv C E (L w₁)(m_q))`.

Since `stageMap C z L (R(Y) f)(q) = χ(m_q) L(slice C z (R(Y) f) 1)(m_q)`, the two agree by the
hypothesis `L(leviDeriv C E w₁) = leviDeriv C E (L w₁)`.

Proof of `rightDerivative_stageMap`. Write `g = q k` with the chosen factorization of
`StageInduction.lean`. Right translation by `k` turns `R(X)` into `R(Y)` with `Y = k X k⁻¹`
(the Library's `rightTranslation_rightDerivative`), and `stageMap_mul_compact` turns right
translation by `k` of `stageMap C z L f` into `stageMap C z L` of the right translate
`x ↦ f(x k)`. The right translate satisfies the hypotheses of the parabolic case: its slices
at unitary `κ` are the slices of `f` at `κ k` (`slice_mul_right`), and its slice at `1` is the
slice of `f` at `k`.

## Tensor products of maps

For spaces `Z_i` of functions on `GL_{n_i}(F)` and linear maps `T_i` on functions on
`GL_{n_i}(F)`, `⊗_i T_i` is `tensorMap T` of `StageTensor.lean` and `prodSpan Z` the Library's
span of the products `m ↦ ∏_i v_i(m_i)`, `v_i ∈ Z_i`.

- `isLeviSmooth_of_mem_prodSpan`, `isLeviSmooth_tensorMap`: if the `Z_i` consist of smooth
  functions, the elements of `prodSpan Z` are smooth on the block Levi, and so are their images
  under `⊗_i T_i` when the `T_i` map `Z_i` to smooth functions.
- `prod_update_eq`: `(∏_{j ≠ i} u_j(m_j)) · w(m_i)` is the product of the family `u` with its
  `i`-th member replaced by `w`.
- `tensorMap_leviDeriv`: if the `Z_i` and their images under the `T_i` consist of smooth
  functions and `T_i (R(X) v) = R(X) (T_i v)` for `v ∈ Z_i` and all `X`, then
  `⊗_i T_i (leviDeriv C E φ) = leviDeriv C E (⊗_i T_i φ)` for `φ ∈ prodSpan Z`. On a product
  this is the Leibniz rule on both sides; the general case follows by linearity.
- `rightDerivative_stageMap_tensorMap`: `rightDerivative_stageMap` for `L = ⊗_i T_i`, with the
  hypotheses on `W` and `L` replaced by `W ≤ prodSpan Z` and the conditions of
  `tensorMap_leviDeriv`.
