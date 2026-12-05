# Canonical factors of automorphy for periodic holomorphic cocycles

Module `Langlands.Analysis.SeveralComplex.PeriodicCocycleFactor`, namespace
`Langlands.Analysis.SeveralComplex`.

Notation as in `Langlands.Analysis.SeveralComplex.PeriodicCocycle`: `V` is a
finite-dimensional complex normed space, `b` a real basis of `V` indexed by a finite type
`J`, `Λ` the lattice of the points `latticePoint b m`, and `D : PeriodicCocycle b ι` a
holomorphic cocycle `G` on a `Λ`-periodic open cover `W` with `Λ`-periodic transition
functions.

The main theorem `PeriodicCocycle.exists_appellHumbert` is the analytic content of the
Appell–Humbert theorem (Mumford, *Abelian varieties*, §2, "The theorem of Appell–Humbert")
for the line bundle on the complex torus `V / Λ` defined by `D`: its pullback to `V` has a
holomorphic trivialization `c` that transforms under `Λ` by a factor of automorphy of the
classical form `α(l) exp (π H(z, l) + (π / 2) H(l, l))`, with `H` hermitian, `E = Im H`
integral on `Λ` and `|α(l)| = 1`. The proof is the classical one through a hermitian metric,
its curvature form and the `∂∂̄`-lemma on the torus. The module does not state the cocycle
relation of `α` or the uniqueness of `(H, α)`.

## Hermitian forms from their imaginary parts

For a real bilinear form `E : V →L[ℝ] V →L[ℝ] ℝ`:

- `hermitianOfImag E x y = E(i x, y) + i E(x, y)`. When `E` is alternating and invariant
  under `i`, this is the hermitian form (complex linear in `x`) whose imaginary part is `E`.
- `hermitianOfImag_zero_left`, `hermitianOfImag_add_left`, `re_hermitianOfImag`
  (`Re H(x, y) = E(i x, y)`).
- `hermitianOfImag_eq_extend`: `x ↦ H(x, y)` is the complex linear extension
  (`StrongDual.extendRCLikeL`) of the real linear form `x ↦ E(i x, y)`; hence
  `differentiable_hermitianOfImag`: `x ↦ H(x, y)` is complex differentiable.
- `hermitianOfImag_sub_swap`: if `E` is alternating and `i`-invariant, then
  `H(x, y) - H(y, x) = 2 i E(x, y)`.

## Smoothness helpers

- `contDiffAt_of_apply_apply`: a family of bilinear forms is smooth at a point if all its
  values `w ↦ Φ w a a'` are.
- `contDiffAt_leviForm`: the Levi form of a function smooth on an open set is smooth there.
- `latticePoint_add`: `latticePoint b (m + m') = latticePoint b m + latticePoint b m'`.

## Results on periodic cocycles

- `PeriodicCocycle.exists_metric_potential` (**curvature of a periodic metric**): there are a
  metric `φ` as in `PeriodicCocycle.exists_metric`, a smooth `Λ`-periodic `ψ : V → ℝ` and a
  constant real bilinear form `T`, symmetric and invariant under `i`, such that
  `leviForm (log φ i) z = leviForm ψ z + T` for `z ∈ W i`.

  Proof: on `W i ∩ W j`, `log φ j = log ‖G i j‖² + log φ i`, and the Levi form of
  `log ‖G i j‖²` vanishes (`leviForm_log_norm_sq_eq_zero`), so the Levi forms of the local
  functions `log φ i` glue to a smooth form `Θ` on `V` (defined with a chosen index `idx z`
  with `z ∈ W (idx z)`), which is periodic because each `φ i` is (`isPeriodic_leviForm`).
  The periodic `∂∂̄`-lemma `exists_periodic_leviForm_add_const_of_locally` of
  `Langlands.Analysis.SeveralComplex.PeriodicDDbar` gives `ψ` with
  `Θ = leviForm ψ + (Θ 0 - leviForm ψ 0)`; put `T = Θ 0 - leviForm ψ 0`. Symmetry and
  `i`-invariance of `T` come from `leviForm_symm` and `leviForm_I_smul`.
- `PeriodicCocycle.exists_factor`: let `c i` be complex differentiable and nonvanishing on
  `W i` with `c j = G i j * c i`, let `m : J → ℤ`, `l = latticePoint b m`, and let `X` be an
  entire function with `‖c i (z + l)‖ = ‖exp (X z)‖ ‖c i z‖` on `W i`. Then there is `a` with
  `‖a‖ = 1` and `c i (z + l) = a * exp (X z) * c i z` on every `W i`.

  Proof: the functions `f i z = c i (z + l) / c i z * exp (-X z)` agree on overlaps (the
  factors `G i j` cancel since `G i j` is periodic), so they define an entire function `F` of
  norm `1`. By the maximum modulus principle on the connected space `V`
  (`Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`) it is constant; take `a = F 0`.
- `PeriodicCocycle.exists_appellHumbert` (**Appell–Humbert data**): there are `c : ι → V → ℂ`
  and `E : V →L[ℝ] V →L[ℝ] ℝ` such that

  - each `c i` is complex differentiable and nonvanishing on `W i`, and
    `c j = G i j * c i` on `W i ∩ W j`;
  - `E x x = 0` and `E (i x) (i y) = E x y` for all `x, y`;
  - `E (latticePoint b m) (latticePoint b m')` is an integer for all `m, m'`;
  - for every `m`, with `l = latticePoint b m`, there is `a` with `‖a‖ = 1` and
    `c i (z + l) = a * exp (π H(z, l) + (π / 2) H(l, l)) * c i z` for all `i` and
    `z ∈ W i`, where `H = hermitianOfImag E`.

  Proof:

  1. Take `φ, ψ, T` from `exists_metric_potential` and `Q z = T(z, z) / 4`; by
     `leviForm_bilin_self` and the symmetry and `i`-invariance of `T`, `leviForm Q = T`.
  2. The functions `p i = log φ i - ψ - Q` are `C²` on `W i` with vanishing Levi form, and
     `p j = p i + log ‖G i j‖²`. `exists_unitary_trivialization` gives `c` with
     `‖c i‖² = exp (p i)`.
  3. Put `E(x, y) = T(i x, y) / (4π)`. It is alternating (from `T(i x, x) = T(i·i x, i x) =
     -T(x, i x) = -T(i x, x)`) and `i`-invariant.
  4. For `X_l(z) = π H(z, l) + (π / 2) H(l, l)` one computes
     `Re X_l(z) = -T(z, l)/4 - T(l, l)/8 = -(Q(z + l) - Q(z))/2`, using
     `Re H(x, y) = E(i x, y) = -T(x, y)/(4π)`. Since `φ i` and `ψ` are periodic,
     `‖c i (z + l)‖² = exp (p i (z + l)) = exp (2 Re X_l(z)) ‖c i z‖²`, and `exists_factor`
     gives the unimodular constant `α(l)`.
  5. Integrality: choose `i` with `0 ∈ W i`; applying the transformation law at `0` for
     `l₁` then `l₂`, and for `l₂` then `l₁`, and comparing (the constants and `c i 0` are
     nonzero) gives `exp (X_{l₂}(l₁) + X_{l₁}(0) - X_{l₁}(l₂) - X_{l₂}(0)) = 1`.
     Since `H(0, ·) = 0`, the exponent is `π (H(l₁, l₂) - H(l₂, l₁)) = 2π i E(l₁, l₂)` by
     `hermitianOfImag_sub_swap`, so `E(l₁, l₂) ∈ ℤ` (`Complex.exp_eq_one_iff`).
