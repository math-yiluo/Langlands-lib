# Right derivatives along curves and on the block Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`). For a smooth function `f : GL_n(F) → ℂ` and a direction
`Y ∈ 𝔤𝔩_n(F)`, the Library's `rightDerivative (matrixModel F n) Y f` is the right derivative
`R(Y) f`. This file computes it along curves and on the Levi `M = B.Levi F` of a block shape
`B` of `N`. It is internal calculus, not a result of the literature: the identities are the
standard facts about left-invariant vector fields on `GL_n(F)`, which Moeglin–Waldspurger
(1989) and the usual treatment of induction in stages use without comment.

## Definitions

- `expCurve F Y t` is `exp(t Y)` as an element of `GL_n(F)` (the Library's
  `matrixExponentialGL F n (t • Y)`); `expCurve_val`, `expCurve_zero` (`exp(0 Y) = 1`) and
  `hasDerivAt_expCurve` (its derivative at `0` is `Y`).
- `compactPart B Y`, for `Y ∈ 𝔤𝔩_N(F)` and a block shape `B`, is the matrix `L - L^*`, where
  `L` is the part of `Y` strictly below the diagonal blocks (entries `(x, y)` with the block
  of `y` before the block of `x`).
- `diagBlock B Y i` is the diagonal block `i` of `Y`, a matrix of size `N_i`.
- `leviExpCurve B hZ t`, for `Z` block upper triangular (`hZ`), is the Levi component
  (`B.leviProjection F`) of `exp(t Z)`, which lies in the standard parabolic.

## Statements

Derivatives along curves in `GL_n(F)`:

- `hasDerivAt_unitsExtension_mul_curve`: for smooth `f`, `g ∈ GL_n(F)` and a curve `γ` of
  matrices with `γ(0) = 1` and `γ'(0) = Y`, the function `t ↦ f̃(g γ(t))` has derivative
  `R(Y) f (g)` at `0`, where `f̃` is the extension of `f` by `0` off the units
  (`unitsExtension f`).
- `hasDerivAt_mul_curve`: the same for a curve `γ` in `GL_n(F)` and `t ↦ f(g γ(t))`.
- `hasDerivAt_mul_expCurve`: in particular `R(Y) f (g)` is the derivative at `0` of
  `t ↦ f(g exp(t Y))`.
- `expCurve_mem_unitaryCompact`: for skew-Hermitian `Y`, `exp(t Y)` lies in the maximal compact
  subgroup `unitaryCompact F n` (`O(n)` or `U(n)`).
- `rightDerivative_mul` (Leibniz rule): for smooth `f₁, f₂`,
  `R(Y)(f₁ f₂)(g) = R(Y) f₁ (g) f₂(g) + f₁(g) R(Y) f₂ (g)`.
- `rightDerivative_of_map_mul`: for smooth `χ` with `χ(g h) = χ(g) χ(h)`,
  `R(Y) χ (g) = χ(g) R(Y) χ (1)`.
- `hasDerivAt_linear_translate`: let `h` be smooth and `V` a finite-dimensional space of
  functions on `GL_n(F)` containing every right translate `x ↦ h(x exp(t Y))`. Then
  `R(Y) h ∈ V`, and for every linear form `Λ` on the functions, `t ↦ Λ(x ↦ h(x exp(t Y)))` has
  derivative `Λ(R(Y) h)` at `0`.

Splitting a direction along a block shape:

- `coordinateBlock_index`: the coordinate `a` of block `i` lies in block `i`.
- `compactPart_mem_skewAdjoint`: `compactPart B Y` is skew-Hermitian.
- `blockTriangular_sub_compactPart`: `Y - compactPart B Y` is block upper triangular for the
  shape (`Matrix.BlockTriangular` for `B.coordinateBlock`).
- `sub_compactPart_index`: `Y - compactPart B Y` has the same diagonal blocks as `Y`.
- `mem_parabolic_of_blockTriangular`: an invertible matrix that is block upper triangular lies
  in the standard parabolic `B.parabolic F`.
- `expCurve_mem_parabolic`: for `Z` block upper triangular, `exp(t Z)` lies in the standard
  parabolic.
- `leviExpCurve_zero` and `hasDerivAt_leviExpCurve`: the Levi curve `t ↦ leviExpCurve B hZ t`
  is `1` at `0`, and its block `i` has derivative `diagBlock B Z i` at `0`.

Derivatives on the Levi (with `prodFun`, `leviSpan`, `coordApply` and `tensorOp` from the
module `LeviTensor`):

- `hasDerivAt_prodFun_mul_curve`: for smooth `w_i`, `m ∈ M` and a curve `μ` in `M` with
  `μ(0) = 1` and block derivatives `Y_i`, the function `t ↦ ∏_i w_i(m_i μ_i(t))` has
  derivative `∑_i (∏_{j ≠ i} w_j(m_j)) · R(Y_i) w_i (m_i)` at `0`.
- `hasDerivAt_leviSpan_mul_curve` (product rule on the Levi): let the subspaces `U_i` consist
  of smooth functions and let the linear maps `D_i` agree with `R(Y_i)` on `U_i`. For
  `φ ∈ leviSpan U`, `m ∈ M` and `μ` as above, `t ↦ φ(m μ(t))` has derivative
  `∑_i (coordApply i D_i φ)(m)` at `0`.
- `tensorOp_coordApply`: if `L_i (D v) = D' (L_i v)` for `v ∈ U_i`, then on `leviSpan U`,
  `⊗_j L_j ∘ coordApply i D = coordApply i D' ∘ ⊗_j L_j`.

## Proofs

The curve lemmas rewrite `R(Y) f (g)` as the Fréchet derivative of `f̃` at `g` applied to
`g Y` (the Library's `rightDerivative_eq_fderiv`) and apply the chain rule to the curve
`t ↦ g γ(t)`; on the units `f̃` agrees with `f`. The derivative of `exp(t Y)` at `0` is
Mathlib's `hasDerivAt_exp_smul_const`, and `exp` maps skew-Hermitian matrices into the unitary
group (`NormedSpace.exp_mem_unitary_of_mem_skewAdjoint`). The Leibniz rule is uniqueness of
derivatives for `t ↦ f₁(g e^{tY}) f₂(g e^{tY})`, the product being smooth as the composite of
the smooth multiplication `ℂ × ℂ → ℂ` with `(f₁, f₂)`. The multiplicative case is the
Library's `rightDerivative_mul_left_of_eq` at `1`.

For `hasDerivAt_linear_translate`, choose finitely many points `x` and functions `e_x ∈ V`
with `v = ∑_x v(x) e_x` for every `v ∈ V` (`exists_interpolation` from `LeviTensor`). Then
`h(· exp(t Y)) = ∑_x h(x exp(t Y)) e_x`; differentiating each coefficient by
`hasDerivAt_mul_expCurve` gives `R(Y) h = ∑_x R(Y) h (x) e_x ∈ V`, and applying `Λ` gives the
derivative of `t ↦ Λ(h(· exp(t Y)))`.

The splitting lemmas are entrywise case distinctions on the order of the blocks of the row
and the column; the standard parabolic is described by `BlockShape.mem_parabolic_iff`, and
`exp` of a block upper triangular matrix is block upper triangular
(`Matrix.BlockTriangular.exp`). The derivative of the Levi curve is that of `exp(t Z)` composed
with the linear map `A ↦ diagBlock B A i`, which agrees with the Levi projection on the
parabolic.

The Levi product rule is Mathlib's `HasDerivAt.fun_finsetProd` on products, with
`hasDerivAt_mul_curve` for each factor, and extends to `leviSpan U` by `leviSpan_induction`;
on a product, `coordApply i D_i` replaces the factor `w_i` by `D_i w_i`
(`coordApply_prodFun`). `tensorOp_coordApply` is checked on products with
`tensorOp_prodFun` and extended by linearity.
