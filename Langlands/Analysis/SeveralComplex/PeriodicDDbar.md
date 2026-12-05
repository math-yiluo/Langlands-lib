# Periodic potentials for closed `(1,1)`-forms

Module `Langlands.Analysis.SeveralComplex.PeriodicDDbar`, namespace
`Langlands.Analysis.SeveralComplex`.

`V` is a complex normed space and `b : Basis J ℝ V` a real basis over a finite type `J`
(so `V` is finite-dimensional), spanning the lattice `Λ`. Periodicity, Fourier coefficients
`coeff μ b g n` and frequencies `freq b n` are those of `Langlands.Analysis.PeriodicFourier`,
and `leviForm u z (a, b) = D²u(z)(a, b) + D²u(z)(i a, i b)` is the real Levi form of
`Langlands.Analysis.SeveralComplex.LeviForm`.

The main theorem is the `∂∂̄`-lemma on the complex torus `V / Λ` for closed real
`(1,1)`-forms, in the following form. A family `Θ z` of real bilinear forms is the
symmetric form attached to a real `(1,1)`-form when it is symmetric and invariant under
multiplication of both arguments by `i`; the form is closed when
`D_c Θ(i a, a') + D_a Θ(i a', c) + D_{a'} Θ(i c, a) = 0`, which is the cyclic identity
`leviForm_cyclic` satisfied by Levi forms of `C³` functions (the alternating form
`ω(a, a') = Θ(i a, a')` is alternating, and `dω(c, a, a')` equals this cyclic sum because
`Θ(i a', c) = -Θ(i c, a')`). The classical statement, a consequence of Hodge theory on the
flat torus (harmonic forms are translation-invariant) together with the `∂∂̄`-lemma for
compact Kähler manifolds, is that such a form differs from a translation-invariant form by
`i ∂∂̄ ψ` for a smooth periodic real `ψ`. The module proves this directly by Fourier series
rather than by Hodge theory.

## Definitions

- `kForm lam a b = lam(a) lam(b) + lam(i a) lam(i b)`, for a real linear form
  `lam : V →ₗ[ℝ] ℝ`. For `lam = freq b n`, `-4π² kForm lam` is the Fourier symbol of the
  Levi form at the frequency `n` (`coeff_leviForm`).

## Results

Linear algebra:

- `kForm_self_nonneg`, `I_smul_I_smul` (`i • i • v = -v`).
- `exists_eq_mul_kForm`: let `lam ≠ 0` be a real linear form and `B` a complex-valued real
  bilinear form that is symmetric, satisfies `B(i a, i a') = B(a, a')` and
  `lam(c) B(i a, a') + lam(a) B(i a', c) + lam(a') B(i c, a) = 0`. Then
  `B = s · kForm lam` for some `s : ℂ`. Proof: choose `c₀` with `lam c₀ = 1`,
  `lam(i c₀) = 0`, and project onto the complex hyperplane `H = {lam = 0, lam ∘ i = 0}`
  along `c₀, i c₀`. For `h, h' ∈ H`, the identity with `(a, a', c) = (h, h', c₀)` gives
  `B(i h, h') = 0`; since `H` is stable under `i`, `B` vanishes on `H × H`. For `h ∈ H`, the
  identity with `(a, a', c) = (h, c₀, i c₀)` gives `B(c₀, h) = 0` (as `i i c₀ = -c₀`), and
  invariance under `i`, applied with `i h ∈ H`, gives `B(i c₀, h) = -B(c₀, i h) = 0`. By
  symmetry, `B(h, ·) = 0` for `h ∈ H`; invariance under `i` and symmetry give
  `B(c₀, i c₀) = 0`. Expanding both arguments along `H`, `c₀` and `i c₀` gives
  `B(a, a') = B(c₀, c₀) · kForm lam a a'`.

Calculus:

- `fderiv_apply_const_eq`: `D(w ↦ Φ w y)(z) c = DΦ(z) c y`.
- `fderiv_ofReal_apply`: the derivative of the complexification of a real function.
- `contDiff_fderiv_fderiv`, `continuous_leviForm_apply`: smoothness of `D²u` and
  continuity of `z ↦ leviForm u z x y` for smooth `u`.
- `isPeriodic_leviForm`: the Levi form of a periodic function is periodic.

Fourier coefficients (`μ` a finite left-invariant measure on `J → Circle`):

- `coeff_fderiv_ofReal`: the derivative rule `coeff_fderiv` for the complexification of a
  smooth periodic real function.
- `coeff_fderiv_fderiv`: `coeff (z ↦ D²g(z)(x, y)) n = -4π² lam(x) lam(y) · coeff g n`
  with `lam = freq b n`.
- `coeff_leviForm`: `coeff (z ↦ leviForm g z x y) n = -4π² kForm lam x y · coeff g n`.

The `∂∂̄`-lemma:

- `exists_periodic_leviForm_add_const_aux`: the theorem below, for a measure `μ` as above
  that is in addition positive on open sets.
- `exists_periodic_leviForm_add_const`: let `Θ : V → V →L[ℝ] V →L[ℝ] ℝ` be `C^∞`,
  `Λ`-periodic, symmetric, `i`-invariant and closed in the sense above. Then there is a
  `C^∞` `Λ`-periodic `ψ : V → ℝ` with `Θ z = leviForm ψ z + (Θ 0 - leviForm ψ 0)` for all
  `z`; that is, `Θ - leviForm ψ` is a constant form. The measure used is Haar measure on
  the torus `J → Circle`.
- `exists_periodic_leviForm_add_const_of_locally`: the same conclusion when `Θ` is `C^∞`,
  periodic and near every point equal to the Levi form of a function that is `C³` there
  (symmetry, `i`-invariance and closedness then follow from `leviForm_symm`,
  `leviForm_I_smul` and `leviForm_cyclic`).

## Proof of the `∂∂̄`-lemma

Write `B_n(a, a') = coeff μ b (z ↦ Θ z a a') n`. It is real bilinear in `(a, a')`
(linearity of coefficients), symmetric and `i`-invariant. Applying the derivative rule to
the closedness identity gives
`lam(c) B_n(i a, a') + lam(a) B_n(i a', c) + lam(a') B_n(i c, a) = 0` with
`lam = freq b n`, after cancelling the common factor `-2π i`. For `n ≠ 0`, `lam ≠ 0`
(`freq_basis`), so `exists_eq_mul_kForm` gives `B_n = S(n) kForm lam`, where
`S(n) = ∑ⱼ B_n(bⱼ, bⱼ) / ∑ⱼ kForm lam bⱼ bⱼ`; the denominator is at least `1` because
`kForm lam bⱼ bⱼ ≥ nⱼ²`. Set `S(0) = 0` (division by zero). Then `‖S(n)‖ ≤ ∑ⱼ ‖B_n(bⱼ, bⱼ)‖`,
so `S` decays rapidly, as the coefficients of the smooth functions `z ↦ Θ z bⱼ bⱼ` do
(`summable_pow_mul_norm_coeff`).

Let `c(m) = -S(-m) / (4π² μ(T))` and `ψ_ℂ = synth b c`. It is smooth and periodic, and
`coeff_synth` gives `4π² coeff ψ_ℂ n = -S(n)`. By `coeff_leviForm`, for `n ≠ 0` the
coefficients of `z ↦ leviForm ψ_ℂ z x y` are `S(n) kForm lam x y = B_n(x, y)`. Hence for
fixed `x, y` the continuous periodic function `z ↦ Θ z x y - leviForm ψ_ℂ z x y` minus the
constant `C = coeff(·) 0 / μ(T)` has all coefficients zero (`coeff_const`), so it is
constant by `eq_zero_of_coeff_eq_zero`. Finally `ψ = Re ψ_ℂ` satisfies
`leviForm ψ z = Re (leviForm ψ_ℂ z)` (`leviForm_comp_clm` with `reCLM`), and taking real
parts gives the statement.
