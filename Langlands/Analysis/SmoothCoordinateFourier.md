# Fourier truncation for real-coordinate profiles

Lean module: `Langlands.Analysis.SmoothCoordinateFourier`, namespace
`Langlands.Analysis`. It supports the proof module
`Langlands.Analysis.SmoothCoordinatePolynomialApproximationProof` of
`SmoothCoordinatePolynomialApproximationStatement`.

## Definitions

- `cosineCoordinates r z` is the point of `J → ℝ` with coordinates
  `r * Re (z j)`, for `z : J → Circle`. On the real-angle cover
  `finiteTorusExp θ` it is `θ ↦ (r cos θⱼ)ⱼ`.
- `coordinateFrequencyBox m` is the finite set of frequencies `a : J → ℤ`
  with `-m ≤ a j ≤ m` for every `j`.

## Main theorem

`exists_uniformFourierBoxApproximation` takes a compact set `S` in a real normed
space `Y`, a real number `r`, a smooth function `F : (J → ℝ) × Y → ℂ` and an
exponent `q`. It gives a constant `C ≥ 0` and coefficients `c y a`. For every `m`,
every `y ∈ S` and every `z : J → Circle`, the function `F (cosineCoordinates r z, y)`
differs from the box partial sum
`∑ a ∈ coordinateFrequencyBox m, c y a * conj (torusCharacter a z)` by at most
`C / (m + 1)^q`. The coefficients are the torus Fourier coefficients
`torusFourierCoeff ν (fun z => F (cosineCoordinates r z, y))` for a Haar
probability measure `ν` on `J → Circle`.

## Proof

Write `H z y = F (cosineCoordinates r z, y)`. Its lift along `finiteTorusExp` is
smooth in the angle and the parameter jointly, as a composition of smooth maps.
Each iterated angle derivative `(torusPartialDeriv j)^[k] (H · y)` is computed on
the cover as an iterated directional derivative along the `j`th coordinate line.
This uses the Library's `torusPartialDeriv_finiteTorusExp` and
`isSmoothFiniteTorusFunction_iterate_torusPartialDeriv`. Therefore it is smooth,
hence continuous, jointly in the angle and the parameter. It descends to a
continuous function on `(J → Circle) × Y` through the open quotient map
`isOpenQuotientMap_finiteTorusExp`. On the compact set `(J → Circle) × S`, one
constant `M` bounds `H` and every derivative of order
`k = q + 2 * card J`.

The decay estimate `one_add_norm_pow_mul_norm_torusFourierCoeff_le` then gives
`(1 + ‖a‖)^k ‖ĉ(a)‖ ≤ B` for every frequency, with
`B = 2^k (1 + card J) M ν(univ)` independent of `y ∈ S`. The coefficients are
absolutely summable by `summable_norm_torusFourierCoeff`. Fourier inversion in
the form `hasSum_torusFourierCoeff_mul_conj_of_isProbabilityMeasure` identifies the
error of the box partial sum with the sum over frequencies outside the box. A
frequency outside the box of radius `m` has `m + 1 ≤ 1 + ‖a‖`. Also
`∏ⱼ (1 + |a j|)^2 ≤ (1 + ‖a‖)^(2 card J)`. So each tail term is at most
`B / (m + 1)^q` times `∏ⱼ (1 + |a j|)^(-2)`. This product is summable over
`ℤ^J` by `summable_prod_one_add_abs_sq_inv`. Summing gives the error bound with
`C = B * ∑' a, ∏ⱼ (1 + |a j|)^(-2)`.

## Provenance

This is a derived lemma with no separate literature source. It combines the
Library's Fourier inversion and rapid-decay estimates on a finite product of
circles with the standard truncation argument for absolutely convergent
Fourier series.
