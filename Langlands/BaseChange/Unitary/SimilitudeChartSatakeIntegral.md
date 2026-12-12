# Chart Satake transforms as product Satake transforms

The module `Langlands.BaseChange.Unitary.SimilitudeChartSatakeIntegral` proves the clause of
`ChartSatakeComparison` that compares the two Satake conditions. Fix a `SimilitudeChartDatum D`
and a multiplier constraint `c`. Let `F` be a spherical extension of the chart function `f`, and
`Φ` one of `φ`. With the normalized chart torus Haar measures `chartTorusHaar₀ c` and
`chartTorusHaarₑ c` (from `SimilitudeChartTorusHaar`), `f, φ` form a chart norm pair exactly
when `F, Φ` form a product norm pair (`isChartNormPair_iff`).

In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285), the Hecke
algebras of the chart groups sit inside the Hecke algebras of the products of the similitude
groups over the places above `p`. Matching functions are then characterized by their Satake
transforms, and this module proves that statement for the Lean charts. The point is that the
chart Satake integral over the chart torus equals the Satake transform over the whole product
torus. Off the chart lattice the Satake coefficients of the extension vanish. On the chart
lattice they agree with those of the chart function.

## Sums over cosets of an open subgroup

Let `G` be a topological group with its Borel σ-algebra.

- `countable_quotient_of_isOpen`: if `G` is second countable, the quotient of `G` by an open
  subgroup is countable. The quotient is discrete and separable.
- `integral_eq_tsum_of_quotient`: let `μ` be a left invariant measure and `U` an open subgroup
  with `μ U = 1` and countably many left cosets. Let `g : G → ℂ` be constant on left cosets of
  `U`, given as `ĝ ∘ QuotientGroup.mk`. Then `∫ g ∂μ = ∑' q, ĝ q`. Each coset is a measurable
  translate of `U` of volume one, so its integral is the value of `ĝ`. If `ĝ` is summable, `g`
  is integrable on the countable disjoint union of the cosets. If not, `g` is not integrable.
  In both cases the two sides agree, as Lean's integral and `tsum` of a non-summable family are
  zero.

## Tori and levels

- `torusι₀_inv_mul_mem_K₀`, `torusιₑ_inv_mul_mem_Kₑ`: two torus points with the same Cartan
  cocharacter (`cartanOrd₀`, `cartanOrdₑ`) differ by a point of the product level. Membership
  in the level is the vanishing of the diagonal orders.
- `torusι₀_torusNorm_mem_K₀`: the relative torus norm maps the extension torus level into the
  ordinary torus level. It preserves equality of cocharacters (`cartanOrd₀_torusNorm_eq`).
- `secondCountableTopology_T₀`, `secondCountableTopology_Tₑ`: the product tori are second
  countable.
- `pi_torusHaar_comap_K₀`, `pi_torusHaar_comap_Kₑ`: the product torus level has volume one
  for the product of the torus Haar measures of the factors.
- `chartTorusQuotientMap₀ c` sends a class of the ordinary chart torus modulo its level
  `chartTorusLevel₀ c` to the class of the same point of the product torus modulo the product
  torus level. `chartTorusQuotientMapₑ c` is the extension analogue. Both are injective
  (`chartTorusQuotientMap₀_injective`, `chartTorusQuotientMapₑ_injective`), because the chart
  torus level is the trace of the product torus level on the chart torus.

## The Satake integrals

`integral_chartTorus₀_eq_satakeTransform₀ c hF ψ hψ`: let `F` be a spherical extension of `f`
and `ψ` a character of the product torus that is trivial on the product torus level. Then the
integral over `chartTorus₀ c`, for `chartTorusHaar₀ c`, of
`satakeCoefficient₀ (chartTestOnProduct (J₀ c) f) t * ψ t` equals `satakeTransform₀ F ψ`. The
proof:

1. The function `t ↦ satakeCoefficient₀ F t * ψ t` on the product torus is invariant under
   right translation by the product torus level (`satakeCoefficient₀_mul_of_mem_K`). Hence
   `satakeTransform₀ F ψ` is the sum of its values over the cosets of the level
   (`integral_eq_tsum_of_quotient`).
2. On the chart torus the integrand equals the same function (`satakeCoefficient₀_eq_chart`).
   Hence the chart integral is the sum of the values over the cosets of the chart torus level,
   pulled back by `chartTorusQuotientMap₀ c`.
3. A coset of the product torus with a nonzero value meets the chart torus. Indeed, a nonzero
   coefficient forces the multiplier order into the chart (`satakeCoefficient₀_eq_zero`). Then
   `multiplierOrd₀_mem_iff` gives a chart torus point with the same cocharacter, and that point
   lies in the same coset. As the map of cosets is injective, the two sums agree.

`integral_chartTorusₑ_eq_satakeTransformₑ` is the same statement for the extension side.

## The comparison of norm pairs

`isChartNormPair_iff c hF hΦ`: for spherical extensions `F` of `f` and `Φ` of `φ`,

`D.IsChartNormPair c (D.chartTorusHaar₀ c) (D.chartTorusHaarₑ c) f φ ↔ D.IsProductNormPair F Φ`.

The Hecke conditions hold on both sides: `f` and `φ` are bi-invariant under the chart levels
(`IsChartSphericalExtension.chart_mem_biInvariant`). `F` and `Φ` are bi-invariant under the
product levels, being spherical. Fix an unramified product character `χ`. The two integrals in
the chart condition are `satakeTransform₀ F χ` and `satakeTransformₑ Φ (torusNormCharacter χ)`.
The second application uses that `torusNormCharacter χ` is trivial on the extension torus
level, by `torusι₀_torusNorm_mem_K₀`.
