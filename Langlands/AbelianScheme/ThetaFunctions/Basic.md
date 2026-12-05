# Hermitian forms and spaces of theta functions for a lattice in `ℂ^d`

Module `Langlands.AbelianScheme.ThetaFunctions.Basic`, namespace
`Langlands.AbelianScheme.ThetaForm` (two lemmas on Riemann forms are in the namespace
`Langlands.AbelianScheme.ComplexRiemannForm`).

Throughout, `Λ` is a `ℤ`-submodule of `Fin d → ℂ`; this module does not assume that it is a
lattice.

## Definitions

- `ThetaForm Λ`: a map `H : (Fin d → ℂ) → (Fin d → ℂ) → ℂ` that is additive and complex linear
  in the first variable (`map_add_left'`, `map_smul_left'`), satisfies `H y x = conj (H x y)`
  (`conj_symm'`), is positive definite (`0 < Re H(x, x)` for `x ≠ 0`, `re_pos'`), and whose
  imaginary part takes even integer values on `Λ × Λ` (`even_im'`). It is used through a
  coercion to functions.
- `H.rightReal x`: the real linear map `y ↦ H x y`; `H.realCLM`: `H` as a continuous real
  bilinear map; `H.left a`: the complex linear map `z ↦ H z a`, as a continuous linear map.
- `H.scale n hn`: the form `n H` for a natural number `n ≠ 0`.
- `H.factor u z = exp (π H(z, u) + π/2 H(u, u))`, the factor of automorphy.
- `H.thetaSpace`: the complex subspace of functions `(Fin d → ℂ) → ℂ` consisting of the entire
  (`Differentiable ℂ`) functions `f` with `f (z + u) = H.factor u z * f z` for all `u ∈ Λ` and
  all `z`. These are the theta functions of `H`.
- `ofRiemann R`: for an integral Riemann form `R : ComplexRiemannForm Λ` (module
  `Langlands.AbelianScheme.ComplexRiemannStatement`) with real form `B = R.realForm`, the form
  `H(x, y) = 2 (B(x, i y) - i B(x, y))`.

## Results

- Algebra of `H`: additivity, linearity and conjugate linearity in each variable
  (`map_add_right`, `map_smul_right`, `map_sub_left`, `map_neg_right`, …), `re_symm`,
  `im_antisymm`, `self_im` (`H(x, x)` is real, `self_eq_re`), `sub_swap`
  (`H(x, y) - H(y, x) = 2 i Im H(x, y)`), `self_re_nonneg`, `eq_zero_of_self_eq_zero`, and
  `map_ofReal_smul_self` (`H(r x, r x) = r² H(x, x)` for real `r`).
- `exists_bound`: `‖H x y‖ ≤ C ‖x‖ ‖y‖` for some `C ≥ 0`; `continuous_self`: `x ↦ H(x, x)` is
  continuous.
- `exists_pos`: there is `c > 0` with `c ‖x‖² ≤ Re H(x, x)` for all `x`.
- `factor_ne_zero`, and `factor_add`:
  `H.factor u (z + a) = exp (π H(a, u)) * H.factor u z`.
- `mem_thetaSpace`: the defining property of `thetaSpace`.
- `tripleProduct_mem` (**theorem of the square for theta functions**): if `f` is a theta
  function of `H`, then for all `a, b` the function `z ↦ f (z - a) f (z - b) f (z + a + b)` is a
  theta function of `3 H`.
- `ComplexRiemannForm.realForm_I_smul_left`: `B(i x, y) = -B(x, i y)`;
  `ComplexRiemannForm.realForm_swap`: `B(y, x) = -B(x, y)`.
- `ofRiemann_apply`: the formula above. The structure fields of `ofRiemann R` show that it is a
  `ThetaForm Λ`: `Re H(x, x) = 2 B(x, i x) > 0` for `x ≠ 0`, and on `Λ × Λ` the imaginary part
  is `-2 B(u, v) = -2 R.integralForm u v`, an even integer.

## Proofs

- The algebraic identities follow from the structure fields by rewriting with `conj_symm`.
- `exists_pos`: `x ↦ Re H(x, x)` attains a minimum `c` on the compact unit sphere, `c > 0` by
  positivity, and `H(r x, r x) = r² H(x, x)` for `r = ‖x‖⁻¹` gives the bound. If the unit sphere
  is empty, the space is zero and any `c` works.
- `tripleProduct_mem`: the product is entire, and translating `z` by `u ∈ Λ` multiplies it by
  `H.factor u (z - a) · H.factor u (z - b) · H.factor u (z + a + b)`. The exponents add up to
  `3 (π H(z, u) + π/2 H(u, u))` because `H` is additive in the first variable and
  `(z - a) + (z - b) + (z + a + b) = 3 z`; this is the factor of `3 H`.
- `ofRiemann`: complex linearity in the first variable follows from writing
  `c • x = Re c • x + Im c • (i x)` and `B(i x, i y) = B(x, y)`; the hermitian symmetry follows
  from `B` being alternating and `realForm_I_smul_left`; the remaining fields are the
  computations stated above.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970, Chapter I, §3 (printed pp. 29–33). There, for a
hermitian form `H` with `E = Im H` integral on the lattice `U` and a map `α : U → ℂ₁^*` with
`α(u₁ + u₂) = α(u₁) α(u₂) exp (i π E(u₁, u₂))`, the sections of the line bundle `L(H, α)` are
the entire functions `θ` with `θ(z + u) = α(u) exp (π H(z, u) + π/2 H(u, u)) θ(z)`. A
`ThetaForm` requires `E` to take even values on the lattice, so that `α = 1` satisfies this
condition, and `thetaSpace` is the space of these sections for `α = 1`. The theorem of the
square in the form of `tripleProduct_mem` is the identity Mumford uses (printed p. 30) to show
that the theta functions for `3 H` have no common zero.

`ofRiemann` turns a Riemann form in the convention of `ComplexRiemannForm` into such a form: its
imaginary part is `-2 B`, an even multiple of the integral form `E = -B` of the source, and its
real part on the diagonal is positive.
