# Spherical extensions of chart test functions

The module `Langlands.BaseChange.Unitary.SimilitudeChartSpherical` extends bi-invariant test
functions on a chart subgroup to spherical test functions on the ambient group. It proves
two clauses of `ChartSatakeComparison` for a `SimilitudeChartDatum`: every function of the
ordinary chart Hecke algebra `Hecke₀ c` has a spherical extension to the ordinary product
`P₀` with respect to its level `K₀`, and every function of the extension chart Hecke algebra
`Heckeₑ c` has one to the extension product `Pₑ` with respect to `Kₑ`. Here "spherical
extension" is the Library predicate `IsChartSphericalExtension`.

This is the step of Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed
pp. 282–285) that regards a Hecke function of the similitude group with constrained
multiplier as a Hecke function of the full group, supported on the double cosets that meet
the subgroup. The construction needs only that the level is compact open and that ambient
double cosets restrict to chart double cosets. The Library predicate
`AmbientDoubleCosetRestricts`, proved for the chart data in
`Langlands.BaseChange.Unitary.SimilitudeLevelCenter`, states this restriction property.

## The abstract construction

Let `P` be a group with a topology, `J` a subgroup and `K` a subgroup of `P`.

- `chartDoubleCosetExtension J K f y`: for a function `f : J → ℂ`, the value of `f` at a
  chosen point `x` of `J` with `y ∈ K x K`, and `0` if no such point exists.
- `mul_mem_doubleCoset_left`, `mul_mem_doubleCoset_right`: double cosets `K x K` are stable
  under left and right multiplication by `K`.

For the remaining results assume `AmbientDoubleCosetRestricts J K` (the preimage in `J` of
`K x K` is the double coset of `x` under `K ∩ J`). Assume also that `f` is a Schwartz–Bruhat
function on `J` that is bi-invariant under `K ∩ J`.

- `chart_apply_eq_of_mem_doubleCoset`: `f` is constant on the points of `J` in one ambient
  double coset `K x K`. By the restriction hypothesis such points differ from `x` by
  elements of `K ∩ J` on both sides.
- `chartDoubleCosetExtension_apply_of_mem`: the extension takes the value `f x` on all of
  `K x K` for every `x ∈ J`. The double coset of the chosen point equals `K x K`.
- `chartDoubleCosetExtension_apply_of_not`: the extension vanishes off the double cosets
  through `J`.
- `chartDoubleCosetExtension_mul_left`, `chartDoubleCosetExtension_mul_right`: the extension
  is invariant under `K` on both sides.
- `isLocallyConstant_chartDoubleCosetExtension`: if multiplication is continuous and `K` is
  open, the extension is locally constant. It is constant on each coset `x K`, which is a
  neighbourhood of `x`.
- `hasCompactSupport_chartDoubleCosetExtension`: if moreover `K` is compact, the extension
  has compact support. The support of `f` is compact and is covered by finitely many sets
  `x (K ∩ J)`. The support of the extension lies in the union of the finitely many compact
  double cosets `K x K` for these `x`. The support is closed because the extension is locally
  constant.
- `exists_isChartSphericalExtension`: under these hypotheses the extension is a
  Schwartz–Bruhat function on `P` and a spherical extension of `f` in the sense of
  `IsChartSphericalExtension J K f`. It is bi-invariant under `K`, equals `f x` on `K x K`
  for `x ∈ J`, and is supported in the union of these double cosets.

## The chart products

For a `SimilitudeChartDatum D` (with `n ≠ 0`):

- `SimilitudeChartDatum.isOpen_K₀`, `isOpen_Kₑ`: for a finite index type, the product
  levels `K₀` and `Kₑ` are open in `P₀` and `Pₑ`, as finite products of open subgroups.
- `SimilitudeChartDatum.isCompact_K₀`, `isCompact_Kₑ`: the product levels are compact, by
  Tychonoff's theorem.
- `SimilitudeChartDatum.exists_sphericalExtension₀ D c f hf`: for a finite index type, every
  `f ∈ D.Hecke₀ c` has a spherical extension `F` with
  `IsChartSphericalExtension (D.J₀ c) D.K₀ f F`.
- `SimilitudeChartDatum.exists_sphericalExtensionₑ D c φ hφ`: the same for
  `φ ∈ D.Heckeₑ c`, with respect to `D.Jₑ c` and `D.Kₑ`.

Both chart statements apply `exists_isChartSphericalExtension` with the restriction
properties `ambientDoubleCosetRestricts₀` and `ambientDoubleCosetRestrictsₑ` of
`Langlands.BaseChange.Unitary.SimilitudeLevelCenter`.
