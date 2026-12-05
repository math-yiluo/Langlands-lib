# The real Levi form

Module `Langlands.Analysis.SeveralComplex.LeviForm`, namespace
`Langlands.Analysis.SeveralComplex`.

`V` is a complex normed space, regarded also as a real one, and `F` a real normed space.
All derivatives are real Fréchet derivatives (`fderiv ℝ`); `D²u(z)` is
`fderiv ℝ (fderiv ℝ u) z` and `D³u(z)` is `fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z`.

## Definitions

- `mulI : V →L[ℝ] V` is multiplication by `i`, as a real linear map.
- `leviForm u z : V →L[ℝ] V →L[ℝ] F` is the real bilinear form
  `L u z (a, b) = D²u(z)(a, b) + D²u(z)(i a, i b)`.

For a real function `u` on `ℂⁿ`, writing `D²u(z)(a, b)` in Wirtinger derivatives shows
`L u z (a, b) = 4 Re Σ_{j,k} (∂²u / ∂z_j ∂z̄_k)(z) a_j b̄_k`: the Levi form is the real
part of four times the complex Hessian of `u`, the symmetric form attached (up to a
constant) to the `(1,1)`-form `i ∂∂̄ u`. The module works with this real description
throughout and never introduces Wirtinger derivatives.

## Results

Calculus (no finite dimension needed):

- `leviForm_apply`: the defining formula.
- `leviForm_I_smul`: `L u z (i a, i b) = L u z (a, b)`.
- `leviForm_symm`: for `u` of class `C²` at `z`, `L u z` is symmetric (symmetry of the
  second derivative, `ContDiffAt.isSymmSndFDerivAt`).
- `leviForm_congr`: the Levi form at `z` depends only on the germ of `u` at `z`.
- `differentiableAt_fderiv_of_contDiffAt`: a `C²` function has differentiable derivative.
- `leviForm_comp_clm`: `L (ℓ ∘ u) z (a, b) = ℓ (L u z (a, b))` for a continuous real
  linear map `ℓ` and `C²` `u`.
- `leviForm_add`, `leviForm_neg`, `leviForm_sub`: additivity for `C²` functions;
  `leviForm_const`: constants have Levi form `0`.
- `hasFDerivAt_bilin_self`: the derivative of `z ↦ B(z, z)` at `w` is `B w + B.flip w`.
- `leviForm_bilin_self`: for a real bilinear form `B` (with values in `ℝ`),
  `L (z ↦ B(z, z)) z (a, b) = B(a, b) + B(b, a) + B(i a, i b) + B(i b, i a)`.

Third derivatives and closedness:

- `fderiv_apply_apply`: for a differentiable family `Φ` of bilinear maps, the derivative of
  `w ↦ Φ w a b` in direction `c` is `DΦ(z)(c)(a, b)`.
- `fderiv_leviForm_apply`: for `u` of class `C³`, the derivative of `w ↦ L u w (a, b)` in
  direction `c` is `D³u(z)(c, a, b) + D³u(z)(c, i a, i b)`.
- `third_symm₁₂`, `third_symm₂₃`: for `u` of class `C³` at `z`, `D³u(z)` is symmetric in
  its first two and in its last two arguments.
- `leviForm_cyclic` (cyclic identity): for `u` of class `C³` at `z`, writing `D_c L(x, y)`
  for the derivative in direction `c` of `w ↦ L u w (x, y)`,
  `D_c L(i a, b) + D_a L(i b, c) + D_b L(i c, a) = 0`.
  This is the closedness of the real `2`-form `(x, y) ↦ L(i x, y)` (the form `i ∂∂̄ u`
  up to a constant), written out for three directions.

Holomorphic functions (`V` finite-dimensional, in universe `0`):

- `contDiffAt_real_of_differentiableOn`: a function `V → ℂ` that is complex
  differentiable on an open set `U` is real `C^∞` at every point of `U`.
- `leviForm_eq_zero_of_differentiableOn`: such a function has Levi form `0` at every
  point of `U`.
- `leviForm_re_eq_zero_of_differentiableOn`: so does its real part.
- `leviForm_log_norm_sq_eq_zero`: if `G` is complex differentiable on the open set `U`,
  `z ∈ U` and `G z ≠ 0`, then `w ↦ log (‖G w‖²)` has Levi form `0` at `z`.
- `exists_differentiableOn_re_eq` (no finite dimension needed): if `s` is a convex open
  subset of `V`, `q : V → ℝ` is `C²` on `s` and `L q z = 0` for every `z ∈ s`, then there
  is `g : V → ℂ`, complex differentiable on `s`, with `Re g = q` on `s`. This is the
  classical fact that a pluriharmonic function on a convex (more generally, simply
  connected) domain is the real part of a holomorphic function.

## Proofs

*Holomorphic functions.* `contDiffAt_real_of_differentiableOn` combines the Library
theorem `Langlands.Analysis.contDiffOn_of_differentiableOn` (complex differentiable on an
open set implies complex `C^∞`) with restriction of scalars. For `h` complex
differentiable near `z`, `Dh(w)(i b) = i Dh(w)(b)` for `w` near `z`; differentiating in
direction `a` gives `D²h(z)(a, i b) = i D²h(z)(a, b)`. With the symmetry of `D²h(z)`,
`D²h(z)(i a, i b) = i D²h(z)(i a, b) = i D²h(z)(b, i a) = i² D²h(z)(b, a)
= −D²h(z)(a, b)`, so the two terms of the Levi form cancel. The real part follows by
`leviForm_comp_clm` with `ℓ = Re`.

*`log ‖G‖²`.* Near `z` the quotient `G w / G z` lies in the slit plane, and
`log (‖G w‖²) = Re (2 log (G w / G z) + 2 log ‖G z‖)` there, with the principal branch
of the complex logarithm. The right side is the real part of a function complex
differentiable on a neighbourhood of `z`, and the Levi form only depends on germs.

*Cyclic identity.* By `fderiv_leviForm_apply` and `i² = −1` the sum equals
`T(c, i a, b) − T(c, a, i b) + T(a, i b, c) − T(a, b, i c) + T(b, i c, a) − T(b, c, i a)`
with `T = D³u(z)`. `T` is symmetric (`third_symm₁₂`, `third_symm₂₃`), so the six terms
cancel in pairs.

*Pluriharmonic primitive.* For `q` real and `C²` on `s`, define
`om(z) = Dq(z) − i Dq(z)(i ·)`, the complex-linear extension of the real functional
`Dq(z)` (Mathlib's `StrongDual.extendRCLikeL`). Its derivative is
`D om(a)(x)(y) = D²q(a)(x, y) − i D²q(a)(x, i y)`. Vanishing of the Levi form,
evaluated at `(x, i y)`, gives `D²q(a)(x, i y) = D²q(a)(i x, y)`; with the symmetry of
`D²q(a)` this makes `D om(a)(x)(y)` symmetric in `x` and `y`. Mathlib's Poincaré lemma on
convex open sets (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`, over `ℂ`)
gives `f` with complex derivative `om(a)` at every `a ∈ s`; in particular `f` is complex
differentiable on `s`. The real part of `om(a)` is `Dq(a)`, so `Re f − q` has zero real
derivative on the convex set `s` and is constant
(`Convex.is_const_of_fderivWithin_eq_zero`). Subtracting that constant from `f` gives `g`.
