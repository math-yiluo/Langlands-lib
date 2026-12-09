# Orbit functionals and integrals over the inversion radical

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.OrbitFubini`.
Notation as in `SliceIntertwining`; `∏ K_i` is the compact Levi of `B` with the product of
measures `μK i` on the blocks; in the Fubini section the `μK i` are σ-finite and `ν` is an
s-finite measure on a measurable space `X`. `μ` is an additive Haar measure on `F`, and the
coordinates of `N_σ` carry the product measure `μ^{dim}`.

## Fubini for orbit functionals

- `orbitIntegrand θ y Φ (k, x) = (∏_i θ_i(y_i)(k_i)) Φ(x)(y k)`, the integrand of the Levi orbit
  functional at the point `y` for a family `Φ` of functions on the Levi indexed by `x`.
- `integrable_leviOrbitFunctional`, `leviOrbitFunctional_integral`: if every
  `orbitIntegrand θ y Φ` is integrable on `∏ K_i × X` for `(∏ μK i) ⊗ ν`, then `x ↦ leviOrbitFunctional θ (Φ x)` is
  `ν`-integrable and the orbit functional of `m ↦ ∫_x Φ(x)(m) dν` is
  `∫_x leviOrbitFunctional θ (Φ x) dν`
  (`integral_integral_swap`).
- `TensorDatum.eval_integral`: the same for the functional of a tensor datum.

## Domination by finitely many translates

- `compactSpan φ`: the span of the right translates `φ(· k)`, `k ∈ K`.
- `exists_kFinite_domination`: if `φ` is continuous and `compactSpan φ` is finite-dimensional,
  there are finitely many `ψ_g ∈ compactSpan φ` and `C` with `‖φ(z k)‖ ≤ C ∑_g ‖ψ_g(z)‖` for all
  `z` and `k ∈ K`. Interpolation (`RealLeviProducts.exists_interp`) writes
  `φ(z k) = ∑_g φ(x_g k) ψ_g(z)`, and `k ↦ φ(x_g k)` is bounded on the compact group `K`.
- `integrable_of_mem_compactSpan`: if `x ↦ φ(P(x) h)` is integrable for every `h`, so is
  `x ↦ ψ(P(x) h)` for every `ψ ∈ compactSpan φ`.

## Joint integrability

- `blockNorm_eq_one_of_mem`, `forwardScale_eq_one`: on the compact Levi `‖det‖ = 1`
  (`Matrix.det_of_mem_unitary`), so `forwardScale` is one.
- `lintegral_inversionRadical_levi`: for continuous `φ`, the lower-integral form of
  `integral_inversionRadical_levi` for `‖φ‖ₑ`, with the product of an additive Haar measure `μ`.
- `integrable_levi_inversion`: let `φ` be continuous with finite-dimensional `compactSpan φ` and
  `x ↦ φ(w⁻¹ n(x) h)` integrable for every `h` (for the product of an additive Haar measure `μ`).
  For a finite measure `ρ` on a second countable space `Z` with a σ-algebra containing the open
  sets, a bounded continuous `c`, a continuous family `ℓ` of compact Levi elements, a Levi
  element `a` and `k ∈ K`, the function `(z, x) ↦ c(z) φ(ι(a ℓ(z)) w⁻¹ n(x) k)` is integrable for
  `ρ` times the product measure. Measurability holds by continuity. For the integral of the
  norm (Tonelli, `lintegral_prod`), fix `z`, put `m = a ℓ(z)`: the change of variables gives
  `forwardScale(m) ∫⁻ ‖φ(ι(m) w⁻¹ n(x) k)‖ = ∫⁻ ‖φ(w⁻¹ n(x) ι'(σ a) ι'(σ ℓ(z)) k)‖`, with
  `forwardScale(m) = forwardScale(a)` and `ι'(σ ℓ(z)) k ∈ K`; the domination bounds the right side
  by `C ∑_g ∫⁻ ‖ψ_g(w⁻¹ n(x) ι'(σ a))‖`, which is finite and independent of `z`.

## Mathematical content

The orbit functionals integrate a value `V` of an induced vector at the points `y κ`, `κ` in the
compact Levi, that is, the vector at `ι(y κ) z`; the change of variables in `N_σ` that moves
`ι(κ)` across depends on `κ`, so the joint integrability is shown by Tonelli and the
`K`-finiteness of the vector rather than by a majorant independent of `κ`.
