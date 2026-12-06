# Transfer of parabolically induced functions along blockwise maps

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)`, `K = unitaryCompact F N`, `B` a block shape
of `N` with standard parabolic `P = B.parabolic F = M U_P`, Levi `M = B.Levi F = ∏_i GL_{N_i}(F)`
and blocks `K_i = unitaryCompact F N_i`. Let `s : Fin B.length → ℂ` be exponents and `δ` blocks
of `B` (`Blocks F B`). The Library's induced space `inducedSpace δ s` consists of the smooth
functions `f` on `G` all of whose iterated right derivatives are left `U_P`-invariant and have
all slices in `leviProduct δ`, the span of the products `m ↦ ∏_i v_i(m_i)` with `v_i` in the
space of `δ_i`. Here the slice of `f` at `g` is `slice B s f g (m) = χ_s(m)⁻¹ f(m g)` with the
normalized inducing character `χ_s(m) = ∏_i |det m_i|_F^{s_i + ρ_i}` (`inducingCharacter`).

This file solves the following problem. Suppose a space `S` of functions on `G` behaves like an
induced space whose slices lie in products of other block spaces `U_i`, and maps `L_i : U_i →
V_i` into spaces `V_i` of smooth functions are given that commute with right translation by
`K_i` and with right derivatives. Then the formula

  `Ψ(h)(x) = χ_s(m(x)) · (⊗_i L_i)(slice_{κ(x)} h)(m(x))`,

where `x = p(x) κ(x)` is a smooth Iwasawa decomposition and `m(x)` is the Levi part of `p(x)`,
defines a linear map `Ψ` on `S` that commutes with right translation by `K` and with right
derivatives. When `V_i = (δ_i)_{K_i}`, `Ψ` maps `S` to the `K`-finite vectors of `I(δ, s)`.
Transfers along mutually inverse maps are mutually inverse (`transfer_transfer`). This is
internal infrastructure for
comparing two models of the same induced representation: the induction in stages
`Ind_P^G(⊗_i π_i)` of Moeglin–Waldspurger 1989, §I.2–I.3, and the Library's standard modules.
The computations are standard properties of parabolic induction.

## Definitions

- `detCharacter F n z g = |det g|_F^z`, with the normalized absolute value
  (`normalizedDeterminantAbs`, i.e. `‖det g‖^{[F:ℝ]}`).
- `TransferData F B s V`, for target spaces `V_i` of functions on `GL_{N_i}(F)`, packages:
  - `S`, a subspace of functions on `G`, whose elements are smooth, stable under right
    translation by `K` and under right derivatives, left `U_P`-invariant, and `K`-finite (the
    span of the right `K`-translates of `h` is finite-dimensional), with
    `slice B s h 1 ∈ leviSpan U` for `h ∈ S`;
  - block spaces `U_i` of smooth functions on `GL_{N_i}(F)`, and the requirement that the
    functions in the `V_i` are smooth;
  - linear maps `L_i` on functions on `GL_{N_i}(F)` that send `U_i` into `V_i` and
    satisfy, for `v ∈ U_i`, `L_i(v(· k)) = (L_i v)(· k)` for `k ∈ K_i` and
    `L_i(R_Y v) = R_Y(L_i v)` for every matrix `Y` (`R_Y` is the right derivative).
- `sliceLinear s g` is `f ↦ slice B s f g` as a linear map.
- For `D : TransferData F B s V` and a smooth compact Iwasawa factor `κ : CompactFactor F N`
  (module `LeviIwasawa`), `D.transfer κ` is the linear map
  `f ↦ (x ↦ χ_s(κ.leviPart B x) · tensorOp D.L (slice B s f (κ.part x)) (κ.leviPart B x))`,
  where `tensorOp` is the blockwise tensor product of linear maps (module `LeviTensor`).

## Statements

Determinant characters:

- `contMDiff_detCharacter`, `detCharacter_mul`, `detCharacter_ne_zero`, and
  `detCharacter_eq_one` (`|det k|_F^z = 1` for `k ∈ K`, via `norm_det_eq_one_of_mem`).
- `inducingCharacter_eq_prodFun`: `χ_s = ∏_i |det(·_i)|_F^{s_i + ρ_i}` as a product function.
- `inducingCharacter_mul`, `inducingCharacter_ne_zero`, `inducingCharacter_eq_one` (on the
  compact Levi subgroup `leviCompact F B = ∏_i K_i`).
- `apply_leviEmbedding_eq`: `f(m) = χ_s(m) · slice B s f 1 (m)` for `m ∈ M`.

Parabolic invariance and derivatives:

- `eq_unipotent_mul_leviEmbedding`: every `p ∈ P` is `u m_p` with `u ∈ U_P`, `m_p` the Levi
  projection of `p`.
- `apply_parabolic_of_invariant`: a left `U_P`-invariant `f` satisfies `f(p) = f(m_p)`.
- `apply_eq_slice_part`: a left `U_P`-invariant `f` is recovered from its slices at the
  compact Iwasawa factors, `f(x) = χ_s(m(x)) · slice_{κ(x)} f (m(x))`.
- `rightDerivative_invariant`: right derivatives of a smooth function invariant under left
  translation by `u` are again invariant under it.
- `exists_linear_rightDerivative`: on a subspace of smooth functions, the right derivative
  `R_Y` agrees with a linear map defined on all functions.
- `exists_hasDerivAt_inducingCharacter` and `hasDerivAt_inducingCharacter_mul`: for a block upper
  triangular `Z` and its Levi curve `μ(t)` (`leviExpCurve`, module `LeviDerivative`), the
  function `t ↦ χ_s(m μ(t)) φ(m μ(t))` for `φ ∈ leviSpan U` has derivative
  `χ_s(m) (c φ(m) + ∑_i (D_i)_{(i)} φ(m))` at `0`, where `c` is the derivative of
  `t ↦ χ_s(μ(t))` at `0` and `D_i` agrees with the right derivative along the `i`-th diagonal
  block of `Z` on `U_i`.

The transfer, for `h ∈ D.S`:

- `transfer_mul` (decomposition formula): for `p ∈ P` and `k ∈ K`,
  `Ψ(h)(p k) = χ_s(m_p) · (⊗_i L_i)(slice B s h k)(m_p)`. Consequences:
  `transfer_parabolic` (`k = 1`) and `transfer_leviEmbedding` (`p = m ∈ M`).
- `transfer_rightTranslation`: `Ψ(h(· k)) = Ψ(h)(· k)` for `k ∈ K`.
- `transfer_unipotent`: `Ψ(h)(u x) = Ψ(h)(x)` for `u ∈ U_P`.
- `transfer_smooth`: `Ψ(h)` is smooth.
- `rightDerivative_transfer_compact`, `rightDerivative_transfer_parabolic`,
  `rightDerivative_transfer_levi`: `R_Y Ψ(h) = Ψ(R_Y h)` at points of `M`, for `Y`
  skew-Hermitian, block upper triangular, and arbitrary, respectively.
- `transfer_rightDerivative`: `R_X Ψ(h) = Ψ(R_X h)` everywhere, for every matrix `X`;
  `iteratedRightDerivative_transfer` iterates it.
- `transfer_slice_eq`: the slice of `Ψ(h)` at `g` is `χ_s(m(g))` times the right translate
  by `m(g)` of `(⊗_i L_i)(slice_{κ(g)} h)`.
- `transfer_slice_mem_of`: if `V_i ≤ V'_i` and the `V'_i` are stable under right
  translation by `GL_{N_i}(F)`, every slice of `Ψ(h)` lies in `leviSpan V'`.
- `slice_transfer_of_mem`: for `k ∈ K`, `slice_k Ψ(h) = (⊗_i L_i)(slice_k h)`.
- `transfer_transfer` (inverse transfers): if `D₂ : TransferData F B s V₂` has maps `L'_i`
  with `L'_i(L_i v) = v` for `v ∈ U_i`, then `D₂.transfer κ (D.transfer κ h) = h`.

When `V_i = (δ i).KFinite` (blocks `δ`), for `h ∈ D.S`:

- `transfer_slice_mem`: every slice of `Ψ(h)` lies in `leviProduct δ`.
- `transfer_mem_inducedSpace`: `Ψ(h) ∈ inducedSpace δ s`.
- `transfer_mem_inducedKFinite`: `Ψ(h) ∈ inducedKFinite δ s`.

## Proofs

`transfer_mul`: by `exists_leviCompact_of_eq_mul` (module `LeviIwasawa`), `κ(p k) = q k` and
`m(p k) = m_p q⁻¹` for some `q ∈ ∏_i K_i`. Then `slice_{q k} h = (slice_k h)(· q)` because
`χ_s(q) = 1`, and `tensorOp_translate` with the `K_i`-equivariance of the `L_i` moves the
translation by `q` through `⊗_i L_i`; the factors `q⁻¹ q` cancel.

Right translation: write `x k = p(x) (κ(x) k)` and apply `transfer_mul`, together with
`slice_{g k} h = slice_g (h(· k))` (`slice_mul_right`). Unipotent invariance: `u x = (u p(x)) κ(x)`
and `u` has trivial Levi projection.

Smoothness: the span `W` of the `K`-translates of `h` is finite-dimensional, so by
`exists_interpolation` there are points `y ∈ t` and functions `e_y ∈ W` with
`w = ∑_y w(y) e_y` for all `w ∈ W`. Applied to `h(· κ(x))`, this gives
`Ψ(h)(x) = ∑_y h(y κ(x)) · χ_s(m(x)) · (⊗_i L_i)(slice_1 e_y)(m(x))`, and each factor is smooth by
`contMDiff_comp_mul_part` and `contMDiff_comp_leviPart_of_mem` (module `LeviIwasawa`); for
`χ_s` the block spaces are the lines spanned by the determinant characters.

Derivatives at `m ∈ M`: split `Y = (Y − c(Y)) + c(Y)` with `c(Y)` skew-Hermitian and
`Y − c(Y)` block upper triangular (`compactPart`, module `LeviDerivative`). For skew-Hermitian
`Y`, `exp(tY) ∈ K`, so `Ψ(h)(m exp(tY))` is a fixed linear functional applied to
`h(· exp(tY)) ∈ W`; differentiating inside the finite-dimensional `W`
(`hasDerivAt_linear_translate`) gives `Ψ(R_Y h)(m)`. For block upper triangular `Z`,
`m exp(tZ) ∈ P` has Levi part `m μ(t)`, so by `transfer_parabolic` and
`hasDerivAt_inducingCharacter_mul` both `R_Z Ψ(h)(m)` and `R_Z h(m)` are computed from the
derivatives along the diagonal blocks; this gives
`slice_1(R_Z h) = c · slice_1 h + ∑_i (D_i)_{(i)} slice_1 h`, and the derivative compatibility
of the `L_i` (`tensorOp_coordApply`) carries this through `⊗_i L_i`.

Derivatives everywhere: write `x = u m k` with `u ∈ U_P`, `m ∈ M`, `k ∈ K`. The left
`U_P`-invariance of `Ψ(h)` and of `Ψ(R_X h)` removes `u`; right translation by `k` commutes with
`R_X` up to replacing `X` by `k X k⁻¹` (`rightTranslation_rightDerivative`) and with `Ψ`
(`transfer_rightTranslation`), which reduces the identity to the Levi case for `h(· k) ∈ S`.

Slices: for `g ∈ G`, `m g = (m p(g)) κ(g)`, so `slice_g Ψ(h)` is `χ_s(m(g))` times the right
translate by `m(g)` of `(⊗_i L_i)(slice_{κ(g)} h)` (`transfer_slice_eq`). Since `κ(g) ∈ K`,
the slice `slice_{κ(g)} h` lies in `leviSpan U` (`slice_mem_of_mem_compact`), so the unshifted
tensor `(⊗_i L_i)(slice_{κ(g)} h)` lies in `leviSpan V` (`tensorOp_mem`). For spaces
`V'_i ⊇ V_i` stable under right translation by all of `GL_{n_i}(F)`, this tensor lies in
`leviSpan V'`, and so does its right translate by `m(g)`; hence `slice_g Ψ(h) ∈ leviSpan V'`
(`transfer_slice_mem_of`). The slice at an arbitrary `g` need not lie in `leviSpan V` itself,
since the `V_i` (for instance spaces of `K_i`-finite vectors) need not be stable under right
translation by the Levi. For `V_i = (δ_i)_{K_i}` take `V'_i` the space of `δ_i`, which is
stable under right translation. At `k ∈ K` the stronger identity
`slice_k Ψ(h) = (⊗_i L_i)(slice_k h)` holds (`slice_transfer_of_mem`, from `transfer_mul` with
`p ∈ M`), so there `slice_k Ψ(h) ∈ leviSpan V`.
Inverse transfers: by this identity, `(⊗_i L'_i)(slice_k Ψ(h)) = slice_k h` for `k ∈ K` by `tensorOp_tensorOp_of_leftInverse`
(module `LeviTensor`), and `apply_eq_slice_part` recovers `h`. Membership in `inducedSpace δ s` then follows from smoothness, `iteratedRightDerivative_transfer`
(the iterated derivatives of `h` stay in `S`), unipotent invariance and the slice statement.
`K`-finiteness: the span of the `K`-translates of `Ψ(h)` is contained in the image under `Ψ` of
the finite-dimensional span of the `K`-translates of `h`.
