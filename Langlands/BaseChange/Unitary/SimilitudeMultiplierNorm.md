# Norms of the multipliers of unramified unitary similitudes

The module `Langlands.BaseChange.Unitary.SimilitudeMultiplierNorm` shows that the scalar
norm `D.scalarNorm : Lˣ →* Fˣ` of an unramified similitude datum
`D : UnramifiedSimilitudeDatum F n` maps multipliers of the upper similitude group to
multipliers of the base similitude group. Here `L = D.extension.L` is cyclic of degree
`d = D.degree` over `F` with generator `σ`, and `ρ = D.coefficientAction` is the action of
the generator on the extended coefficients.

## Results

- `coefficientAction_pow_scalar`: `ρ^k` acts on scalars by `σ^k`.
- `coefficientAction_pow_conj`: `ρ^k` commutes with the coefficient conjugation.
- `coefficientAction_prod_powers`: for every coefficient `x`, the product
  `∏_{k < d} ρ^k(x)` is fixed by `ρ`. This uses `ρ^d = 1` (`coefficientAction_period`) and
  `d > 0`.
- `scalarNorm_mem_normImage`: if `t ∈ D.upper.normImage`, then
  `D.scalarNorm t ∈ D.base.normImage`.
- `scalarNorm_mem_range_multiplier`: if `t` is a multiplier of `D.upper`, then
  `D.scalarNorm t` is a multiplier of `D.base`. For `n` even every unit of `F` is a
  multiplier (`range_multiplier_eq_top_of_even`). For `n` odd, the multipliers on both sides
  are the norm images (`range_multiplier_eq_normImage_of_odd`).

## Proof of `scalarNorm_mem_normImage`

Write `C.scalar t = m · m̄` with `m` a unit of the upper coefficient algebra, and let
`μ = ∏_{k < d} ρ^k(m)`. Then `μ` is fixed by `ρ`, so it is the image `μ₀` of a base
coefficient (`coefficientAction_fixed`). The same holds for `∏_{k < d} ρ^k(m⁻¹)`, whose
image is inverse to `μ`. Since the coefficient extension is injective, `μ₀` is a unit.
Because `ρ` commutes with the conjugation and acts on scalars by `σ`,

`μ · μ̄ = ∏_{k < d} ρ^k(m · m̄) = scalar(∏_{k < d} σ^k(t)) = scalar(N_{L/F}(t))`,

by `IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`. The coefficient extension commutes
with the conjugation and sends base scalars to the scalars of their images in `L`
(`coefficientExtend_conj`, `coefficientExtend_scalar`). By injectivity,
`μ₀ · μ̄₀ = D.base.scalar (N_{L/F}(t))`.

The statement is derived: it is the multiplier part of the fact that the base-change norm
maps the twisted classes of the extension group to classes of the base group (Kottwitz,
*Base change for unit elements of Hecke algebras*, introduction, pp. 237–239).
`UnramifiedSimilitudeDatum.norm_multiplier` computes the multiplier of the ordered norm of a
single element.
