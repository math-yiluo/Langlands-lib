# Orders of multipliers and of the common norm in the chart products

The module `Langlands.BaseChange.Unitary.SimilitudeChartOrd` computes orders of
multipliers and of norms for unramified similitude data. It proves three clauses of
`ChartSatakeComparison` for a `SimilitudeChartDatum`:

- the clause on the order of the common norm;
- the ordinary clause and the extension clause that compare the multiplier orders of a
  torus point with the Cartan cocharacters of chart torus points.

Both facts are used in the description of the Hecke algebras of the similitude groups with
constrained multiplier in Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed
pp. 282–285). For an unramified extension of degree `d`, the norm of an element of order
`k` has order `d k`. A multiplier of order zero is the multiplier of a central point of the
hyperspecial level. The Lean proofs below derive both from the Library definitions, through
compactness of powers.

## Local fields and étale coordinates

- `ord_eq_zero_iff_of_mul_eq_one`: if `x y = 1` in a local field, then `ord x = 0` exactly
  when `x` and `y` are integral.
- `ord_eq_zero_iff_hasCompactPowers`: a unit of a nonarchimedean local field has order zero
  exactly when it and its inverse have compact powers (`HasCompactPowers`).
- `UnramifiedEtaleCoordinates.HasConstantOrd x k`: every component of `x` in the product
  `L = ∏ⱼ Bⱼ` of the component fields has order `k`.
- `UnramifiedEtaleCoordinates.ord_algebraMap`: a base scalar has the same order in every
  component field. This restates the field `unramified`.
- `units_apply_ne_zero`, `ord_units_mul_apply`, `ord_units_inv_apply`: components of units
  are nonzero, and the component orders of units are additive.
- `UnramifiedEtaleCoordinates.ord_eq_zero_iff_hasCompactPowers`: a unit of `L` has order
  zero in every component exactly when it and its inverse have compact powers
  (`hasCompactPowers_iff`).
- `hasConstantOrd_zero_algEquiv`, `hasConstantOrd_algEquiv`: an algebra automorphism of `L`
  over the base field preserves units of constant order `k`. Every such automorphism is
  continuous (`continuous_algEquiv`), which gives the case `k = 0`. In general the proof
  divides by the image of a base scalar of order `k`, which the automorphism fixes.

## Similitude models

- `SimilitudeModel.hasCompactPowers_scalar_iff`: the scalar map of a similitude model is a
  closed embedding. A scalar therefore has compact powers exactly when its image does: the
  preimage of a compact set is compact.
- `SimilitudeModel.valuation_scalar_eq_one_iff`: the scalar of a unit `t` has valuation one
  at every index exactly when `t` and `t⁻¹` have compact powers.
- `UnramifiedSimilitudeDatum.valuation_base_scalar_eq_one_iff`: in the base model this holds
  exactly when `ord t = 0`.
- `UnramifiedSimilitudeDatum.valuation_upper_scalar_eq_one_iff`: in the upper model it holds
  exactly when `t` has order zero in every component.

## Chart products

- `SimilitudeChartDatum.ord_commonNorm`: if `s` is a unit of the common extension algebra
  and every component of `s` has order `k`, then the common norm of `s` has order
  `degree * k`. The image of the norm in `L` is the product of the conjugates
  `generatorⁱ s` for `i < degree` (`IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`). Each
  conjugate has constant order `k`, so in any component the order of the product is
  `degree * k`. That component order equals the order of the norm in `F₀` (`ord_algebraMap`).
- `SimilitudeChartDatum.multiplierOrd₀_mem_iff`, `multiplierOrdₑ_mem_iff`: for a torus point
  `t`, the multiplier orders of `t` are those of an element of the chart multiplier group
  `C₀ c` (respectively `Cₑ c`) exactly when some torus point `t'` in the chart has the same
  Cartan cocharacter as `t`. These need `n ≠ 0`.
  - Forward: the multiplier of `t`, inverted and multiplied by the chosen element of the
    chart multiplier group, has order zero at every factor. By
    `exists_central_of_valuation_eq_one` it is the multiplier of a central diagonal point
    `z` of the hyperspecial level. Then `t' = t z` lies in the chart, and `diagonalOrd z = 0`
    (`mem_K_iff_diagonalOrd_eq_zero`), so `t'` and `t` have the same cocharacter.
  - Backward: equal cocharacters put `t'⁻¹ t` in the hyperspecial level. Its multiplier then
    has valuation one at every index (`valuation_scalar_multiplier_of_mem_K`), hence order
    zero, so the multipliers of `t` and of `t'` have equal orders.
