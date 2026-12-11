# Satake coefficients of spherical extensions on the chart products

The module `Langlands.BaseChange.Unitary.SimilitudeChartCoefficients` compares the Satake
coefficients of a spherical extension with those of the chart function it extends. Here the
Satake coefficient `D.satakeCoefficient₀ F t` of a `SimilitudeChartDatum D` is the integral of
`u ↦ F (torusι₀ t * radicalι₀ u)` over the product of the unipotent radicals, multiplied by the
product of the square roots of the factor moduli. The same holds for `satakeCoefficientₑ`. The
module proves four clauses of `ChartSatakeComparison`, which concern the spherical extension
`F` of a chart function `f`:

- on the chart lattice, the coefficient of `F` is that of `chartTestOnProduct (D.J₀ c) f`;
- off the multiplier orders of the chart, the coefficient of `F` vanishes;

and the same two for the extension side. In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990
§6.1 (printed pp. 282–285), the chart Hecke algebras embed in the Hecke algebras of the
products. A spherical function is then supported on the double cosets that meet the chart.
These clauses are the corresponding statements for the constant terms.

## Spherical extensions

For subgroups `J` and `K` of a topological group `P`, a chart function `f` on `J` and a
spherical extension `F` (`IsChartSphericalExtension J K f F`):

- `IsChartSphericalExtension.apply_of_mem`, `apply_eq_chartTestOnProduct`: on `J`, the
  function `F` equals `f`, which is `chartTestOnProduct J f` there.
- `IsChartSphericalExtension.chart_mem_biInvariant`: `f` is bi-invariant under
  `K.subgroupOf J`.
- `IsChartSphericalExtension.exists_mem_doubleCoset`: every point where `F` does not vanish
  lies in a double coset `K x K` with `x ∈ J`.

## Similitude models

Let `C` be a `SimilitudeModel` over a topological ring that is Hausdorff, with `n ≠ 0`.

- `SimilitudeModel.locallyCompactSpace_N`: the unipotent radical is locally compact, since its
  level subgroup is a compact open subgroup.
- `SimilitudeModel.torusConj_preimage_radicalLevel`: conjugation by a diagonal point `k` in the
  hyperspecial group `C.K` maps the radical level onto itself.
- `SimilitudeModel.torusConj_mul`: `torusConj (t * k)` is `torusConj k` followed by
  `torusConj t`.
- `SimilitudeModel.borelModulus_eq_one_of_mem_K`: for such `k` the modulus `borelModulus k` is
  `1`. The proof compares the measures of the radical level and its preimage
  (`mulEquivHaarChar_smul_preimage`).
- `SimilitudeModel.map_torusConj_radicalHaar`, `measurePreserving_torusConj`: conjugation by
  such `k` preserves `radicalHaar`.
- `SimilitudeModel.borelModulus_mul_of_mem_K`: `borelModulus (t * k) = borelModulus t` for
  such `k`, by `mulEquivHaarChar_trans`.

## The chart datum

For a `SimilitudeChartDatum D`:

- `SimilitudeChartDatum.multiplierOrd₀_mul`, `multiplierOrdₑ_mul`: the multiplier orders are
  additive.
- `SimilitudeChartDatum.multiplierOrdHom₀`: the ordinary multiplier orders as a homomorphism
  `D.A₀ →* Multiplicative (I → ℤ)`, with `multiplierOrdHom₀_apply`.
- `SimilitudeChartDatum.multiplierOrd₀_ν₀_of_mem_K`, `multiplierOrdₑ_νₑ_of_mem_K`: the
  multipliers of points of the levels `K₀` and `Kₑ` have order zero.
- `SimilitudeChartDatum.multiplierOrd₀_ν₀_of_mem_doubleCoset`,
  `multiplierOrdₑ_νₑ_of_mem_doubleCoset`: multiplier orders are constant on the double cosets
  of the levels.
- `SimilitudeChartDatum.satakeCoefficient₀_eq_chart c hF t ht`,
  `satakeCoefficientₑ_eq_chart`: if `F` is a spherical extension of `f` and `torusι₀ t` lies
  in the chart `J₀ c`, then `D.satakeCoefficient₀ F t` equals
  `D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t`. The radical has trivial
  multipliers (`ν₀_radicalι₀`), so `torusι₀ t * radicalι₀ u` lies in the chart, and the two
  integrands agree there.
- `SimilitudeChartDatum.satakeCoefficient₀_eq_zero c hF t ht`, `satakeCoefficientₑ_eq_zero`:
  if the multiplier orders of `ν₀ (torusι₀ t)` are not those of an element of `C₀ c`, then
  `D.satakeCoefficient₀ F t = 0`. If the integrand did not vanish at some `u`, the point
  `torusι₀ t * radicalι₀ u` would lie in a double coset `K₀ x K₀` with `x` in the chart. Its
  multiplier orders would then be those of `ν₀ x ∈ C₀ c`.
- `SimilitudeChartDatum.satakeCoefficient₀_mul_of_mem_K hF t k hk`,
  `satakeCoefficientₑ_mul_of_mem_K`: for `F` bi-invariant under the level and a torus point
  `k` in the level, the coefficient at `t * k` equals that at `t`. The proof writes
  `torusι₀ (t * k) * radicalι₀ u` as `torusι₀ t * radicalι₀ (k u k⁻¹) * torusι₀ k`. It uses
  right invariance, the measure-preserving change of variables `u ↦ k u k⁻¹` on each factor
  (`measurePreserving_pi`), and `borelModulus_mul_of_mem_K`.
