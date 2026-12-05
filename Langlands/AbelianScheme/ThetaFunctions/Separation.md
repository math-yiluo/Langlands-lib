# Theta functions of `3 H` separate the points of the torus

Module `Langlands.AbelianScheme.ThetaFunctions.Separation`, namespace
`Langlands.AbelianScheme` (the two general lemmas) and `Langlands.AbelianScheme.ThetaForm` (the
rest).

`Λ` is a `ℤ`-submodule of `Fin d → ℂ` and `H : ThetaForm Λ` (module
`Langlands.AbelianScheme.ThetaFunctions.Basic`); the results about lattices assume
`DiscreteTopology Λ` and `IsZLattice ℝ Λ`. The two general lemmas are about holomorphic
functions on a finite-dimensional complex normed space `E`.

## Definitions

- `H.imForm`: the real bilinear form `(x, y) ↦ Im H(x, y)`.
- `H.translate τ f z = exp (-π H(z, τ)) f (z + τ)`, the translate of `f` by `τ`.

## Results

- `continuous_fderiv_apply_of_differentiable`: for a holomorphic `f : E → ℂ` and `u : E`, the
  map `x ↦ fderiv ℂ f x u` is continuous.
- `exists_eq_mul_exp_of_mul_mul_eq`: let `f, ψ : E → ℂ` be holomorphic and not identically
  zero, and suppose that `ψ x ψ y ψ (s - x - y) = γ f x f y f (s - x - y)` for all `x, y` (for
  fixed `s` and `γ`). Then there are `A ∈ ℂ` and a continuous complex linear form `ℓ` with
  `ψ x = A exp (ℓ x) f x` for all `x`.
- `imForm_apply`, and `imForm_nondegenerate`: `Im H` is nondegenerate.
- `exists_im_int_of_notMem`: if `σ ∉ Λ`, there is `τ` with `Im H(τ, u) ∈ ℤ` for all `u ∈ Λ` and
  `Im H(τ, σ) ∉ ℤ`.
- `translate_mem`: if `Im H(τ, u) ∈ ℤ` for all `u ∈ Λ`, then `H.translate τ` maps theta
  functions of `H` to theta functions of `H`. `translate_ne_zero`: it maps nonzero functions
  to nonzero functions.
- `translate_add`: if `f (x + σ) = A exp (π H(x, σ)) f x` for all `x`, then
  `H.translate τ f (z + σ) = A exp (π (H(τ, σ) - H(σ, τ))) exp (π H(z, σ)) H.translate τ f z`.
- `eq_of_add_eq_mul_exp`: if a nonzero theta function `f` of `H` satisfies
  `f (x + σ) = A exp (ℓ x) f x` with `ℓ` complex linear, then `ℓ x = π H(x, σ)` for all `x`.
- `exists_add_eq_mul_exp`: if a theta function `f` of `H` satisfies
  `f (x + σ) f (y + σ) f (s - x - y + σ) = γ f x f y f (s - x - y)` for all `x, y`, then
  `f (x + σ) = A exp (π H(x, σ)) f x` for some constant `A`.
- `mem_of_forall_add_eq`: if `H` has a nonzero theta function and every theta function `f` of
  `H` satisfies `f (x + σ) = A_f exp (π H(x, σ)) f x` for some constant `A_f`, then `σ ∈ Λ`.
- `sub_mem_of_forall_eq_mul` (**separation of points**): if every theta function `φ` of `3 H`
  satisfies `φ z₂ = γ φ z₁` (for fixed `γ`), then `z₂ - z₁ ∈ Λ`.

## Proofs

- `continuous_fderiv_apply_of_differentiable`: `f` is `C¹` by `contDiff_of_differentiable`
  (module `Langlands.Analysis.SeveralComplex.EntireIdentity`).
- `exists_eq_mul_exp_of_mul_mul_eq`. Write `W_u(x) = f x Dψ(x) u - ψ x Df(x) u`, where `D` is
  `fderiv ℂ`. Replacing `(x, y)` by `(x + t u, y - t u)` keeps `s - x - y` fixed;
  differentiating the identity in `t` at `0` and eliminating `γ` with the identity itself gives
  `ψ (s - x - y) (f y ψ y W_u(x) - f x ψ x W_u(y)) = 0`. The function `x ↦ ψ (s - x - y)` is
  holomorphic and not identically zero and the other factor is continuous in `x`, so
  `eq_zero_of_mul_eq_zero` removes it: `f y ψ y W_u(x) = f x ψ x W_u(y)` for all `x, y, u`.
  Choose `y₀` with `f y₀ ψ y₀ ≠ 0` (two dense open sets meet) and put
  `ℓ = (f y₀ ψ y₀)⁻¹ (f y₀ Dψ(y₀) - ψ y₀ Df(y₀))`; then `W_u(x) = ℓ(u) f x ψ x`. For
  `g = ψ exp (-ℓ)` this says `f Dg = g Df`, so the Wronskian criterion
  `mul_eq_mul_of_wronskian_eq_zero` makes `g` a constant multiple of `f`.
- `imForm_nondegenerate`: `Im H(m, i m) = -Re H(m, m)` and `Im H(i m, m) = Re H(m, m)`, which
  are nonzero for `m ≠ 0`.
- `exists_im_int_of_notMem`: a `ℤ`-basis of `Λ` is a real basis `b` of `ℂ^d`
  (`Basis.ofZLatticeBasis`), and `x ∈ Λ` exactly when all coordinates `b.repr x i` are integers.
  Since `σ ∉ Λ`, some coordinate `b.repr σ i` is not an integer. As `Im H` is nondegenerate,
  the coordinate function `b.coord i` is `Im H(τ, ·)` for some `τ`
  (`LinearMap.BilinForm.toDual`); this `τ` works.
- `translate_mem`: the translate is entire, and under `z ↦ z + u` with `u ∈ Λ` it acquires the
  factor `H.factor u z · exp (π (H(τ, u) - H(u, τ)))`. The second exponential is
  `exp (2 π i Im H(τ, u)) = 1`.
- `translate_add`: a direct computation with `factor_add` and the linearity of `H`.
- `eq_of_add_eq_mul_exp`: compare the two ways of computing `f (x₀ + u + σ)` for `u ∈ Λ` and a
  point `x₀` with `f x₀ ≠ 0`: `exp (ℓ u) = exp (π H(σ, u))`, so `ℓ u - π H(σ, u) ∈ 2 π i ℤ`. The
  real linear form `u ↦ Re (ℓ u - π H(σ, u))` therefore vanishes on `Λ`, which spans `ℂ^d` over
  `ℝ` (`IsZLattice.span_top`), so it vanishes everywhere: `Re ℓ x = π Re H(σ, x)` for all `x`.
  Applying this to `i x` gives the imaginary parts, using that `ℓ` is complex linear and `H` is
  conjugate linear in the second variable; hence `ℓ x = π H(x, σ)`.
- `exists_add_eq_mul_exp`: for `f = 0` take `A = 0`. Otherwise apply
  `exists_eq_mul_exp_of_mul_mul_eq` to `f` and `ψ = f (· + σ)`, and identify `ℓ` by
  `eq_of_add_eq_mul_exp`.
- `mem_of_forall_add_eq`: suppose `σ ∉ Λ`, and take `τ` from `exists_im_int_of_notMem`. Let
  `θ` be the given nonzero theta function with multiplier `A` (`A ≠ 0`), and `θ'` its translate
  by `τ`, a nonzero theta function. By `translate_add` the multiplier of `θ'` is `A ζ` with
  `ζ = exp (π (H(τ, σ) - H(σ, τ))) = exp (2 π i Im H(τ, σ)) ≠ 1`. The theta function `θ + θ'`
  has a multiplier `A''`, so `(A - A'') θ + (A ζ - A'') θ' = 0`. Translating this identity by
  `σ` and subtracting `A` times it gives `(A ζ - A'') A (ζ - 1) θ' = 0`, hence `A'' = A ζ`.
  Then `(A - A ζ) θ = 0` with `A - A ζ ≠ 0`, so `θ = 0`, a contradiction.
- `sub_mem_of_forall_eq_mul`: put `σ = z₂ - z₁` and `s = 3 z₁`. For a theta function `f` of
  `H` and all `x, y`, the hypothesis applied to the triple product with `a = z₁ - x`,
  `b = z₁ - y` (a theta function of `3 H` by `tripleProduct_mem`) is the identity
  `f (x + σ) f (y + σ) f (s - x - y + σ) = γ f x f y f (s - x - y)`. So
  `exists_add_eq_mul_exp` applies to every `f`, and `mem_of_forall_add_eq`, with the nonzero
  theta function of `exists_mem_ne_zero` (module
  `Langlands.AbelianScheme.ThetaFunctions.Existence`), gives `σ ∈ Λ`.

## Relation to the source

D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in
Mathematics 5, Oxford University Press, 1970, Chapter I, §3, proof of the theorem of Lefschetz,
printed pp. 30–32. Mumford supposes `φ(z₂) = γ φ(z₁)` for all theta functions `φ` for
`(3H, α³)` and applies it to the triple products. Taking logarithmic derivatives in `a`, he
finds that `θ(z + σ) = A e^{l(z)} θ(z)` with `l` complex linear, and comparing multipliers under
`z ↦ z + u`, `u ∈ U`, that `l(u) = π H(u, σ)` and `E(σ, u) ∈ ℤ` for all `u ∈ U`.

- The first step is `exists_eq_mul_exp_of_mul_mul_eq`. Instead of logarithmic derivatives,
  which are meromorphic, it differentiates the identity along `(x + t u, y - t u)` and uses a
  Wronskian, which keeps all functions holomorphic.
- The second step is `eq_of_add_eq_mul_exp`, the same argument as Mumford's, with the
  pure imaginary values extended from `Λ` to `ℂ^d` by real linearity.
- To exclude `σ ∉ Λ`, Mumford observes that every theta function for `(H, α)` would then be a
  theta function for the larger lattice `U + ℤ σ` and some multiplicator `α'`, and compares
  the dimensions `√(det E)` of these spaces. `mem_of_forall_add_eq` replaces this dimension
  count: the translation operator `θ ↦ exp (-π H(·, τ)) θ(· + τ)`, for `τ` in the lattice dual
  to `Λ` under `Im H` (an operator of the Heisenberg group of the polarization), preserves the
  theta functions but multiplies the multiplier of `σ` by `exp (2 π i Im H(τ, σ)) ≠ 1`, and two
  different multipliers cannot both be multipliers of `θ + θ'`. This needs only one nonzero
  theta function of `H` and no dimension formula.
