# Coset conditions on a regular conjugacy fibre of the rational unitary group

The module `Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset` proves the coset condition
for the good levels of the rational unitary group `G₀` of a central simple unitary datum at the
points of a regular conjugacy fibre, at almost every place and then away from a finite set of
places. It is the counterpart for `G₀` of
[`HarrisClozelDivisionFibreCoset`](HarrisClozelDivisionFibreCoset.md), with the twist replaced by
the identity.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md)),
`G_ℚ = divisionRationalGroup D` the unit group scheme of `A` over `ℚ` and
`G₀ = D.rationalUnitaryGroupScheme` its rational unitary group, included in `G_ℚ` by
`unitaryDivisionInclusion D`, with good levels `unitaryGoodLevels D` and, for a finite set `T` of
places, good units `unitaryAwayUnits D T ⊆ G₀(𝔸_ℚ)^T`
([`HarrisClozelUnitaryGoodLevels`](HarrisClozelUnitaryGoodLevels.md)).
`divisionRationalLocalPoint D v a` is the point of `G_ℚ(ℚ_v)` with coordinates `1 ⊗ a`, and
`divisionRationalChartUnits D c` gives the matrix coordinates `∏_{w ∣ p} GL_n(F_w)` of a point of
`G_ℚ(ℚ_p)` in the charts of `c`
([`HarrisClozelDivisionRationalGoodPlaces`](HarrisClozelDivisionRationalGoodPlaces.md),
[`HarrisClozelDivisionChartLevels`](HarrisClozelDivisionChartLevels.md)). The coset condition
`IsTwistedCosetCondition (MonoidHom.id _) y K` says that every `x` with `x⁻¹ y x ∈ K` is `c k` with
`c` commuting with `y` and `k ∈ K`.

## Results

- `charpoly_divisionRationalChartUnits_conj D c a g w`: for `A` central simple over `F`, a chart
  `c` at a prime `p`, `a ∈ Aˣ`, `g ∈ G_ℚ(ℚ_p)` and a place `w ∣ p` of `F`, the characteristic
  polynomial of the component at `w` of the matrix coordinates of `g⁻¹ (1 ⊗ a) g` is the image in
  `F_w[X]` of the reduced characteristic polynomial of `a` over `F`.
- `eventually_isTwistedCosetCondition_unitaryGoodLevels D a hreg`: let `A` be central simple over
  `F` and `a ∈ Aˣ` with separable reduced characteristic polynomial over `F`. For all but finitely
  many finite places `q` of `ℚ`, every `y` in the good level of `G₀(ℚ_q)` whose image in
  `G_ℚ(ℚ_q)` equals `g⁻¹ (1 ⊗ a) g` for some `g ∈ G_ℚ(ℚ_q)` satisfies the coset condition for the
  good level.
- `IsUnitaryConjugateFibreAway D T a δ` (definition), for a finite set `T` of places, `a ∈ Aˣ`
  and `δ ∈ G₀(𝔸_ℚ)^T`: at every place `i ∉ T` the image of the component `δ_i` in `G_ℚ(ℚ_i)` is
  `g⁻¹ (1 ⊗ a) g` for some `g ∈ G_ℚ(ℚ_i)`.
- `exists_finset_isTwistedCosetCondition_unitaryAwayUnits D a hreg`: with `A` and `a` as above,
  there is a finite set `S` of places of `ℚ` such that for every finite `T ⊇ S` and every
  `δ ∈ unitaryAwayUnits D T` with `IsUnitaryConjugateFibreAway D T a δ`, `δ` satisfies
  `IsTwistedCosetCondition (MonoidHom.id _) δ (unitaryAwayUnits D T)`.

## Proofs

`charpoly_divisionRationalChartUnits_conj`: the matrix coordinates are multiplicative, so the
component at `w` is `X⁻¹ M X` with `M` the component of the point of `a`;
`Matrix.charpoly_mul_comm` removes the conjugation and
`charpoly_chartEquiv_divisionRationalLocalPoint` computes the characteristic polynomial of `M`.

`eventually_isTwistedCosetCondition_unitaryGoodLevels`: let `r ≠ 0` be the resultant of the
reduced characteristic polynomial `P` of `a` and its derivative (`resultant_derivative_ne_zero`).
Take `q = rationalPrimePlace p` good and with `r⁻¹` integral at every place above `q`, and let
`c = divisionGoodChart D hq`. The good level is `unitaryLevel c`
(`unitaryGoodLevels_of_isDivisionGoodPlace`), and the matrix coordinates of `y` in the chart are
those of its image in `G_ℚ(ℚ_q)` (`affinePointsEquiv_unitaryDivisionInclusion_inr`). Since `y`
lies in the good level, these coordinates lie in `∏_{w ∣ p} GL_n(O_w)`; by the previous result
their characteristic polynomial at `w` is the image of `P`, so its resultant with its derivative
is the image of `r` (`resultant_derivative_map`), and `separable_charpoly_integralMatrixOf` gives
separability over `O_w`. Thus the coordinates are integral regular and
`isTwistedCosetCondition_unitaryLevel` applies.

For `exists_finset_isTwistedCosetCondition_unitaryAwayUnits`, `S` is the union of the infinite
place and the finite set of finite places where the conclusion of the previous theorem fails.
`isTwistedCosetCondition_awayUnit`, applied with the identity on `G₀(𝔸_ℚ)` and on every
`G₀(ℚ_i)` and with `isUniformlyIntegral_unitaryGoodLevels`, glues the local conditions outside
`T`; its twist of `G₀(𝔸_ℚ)^T` is the identity.

## Scope

- Regularity is assumed as separability over `F` of the reduced characteristic polynomial of `a`,
  with `A` central simple over `F`.
- Membership of `δ` in the good units is a hypothesis of the last theorem; for a given adelic point
  it holds outside the finitely many places of `eventually_atPlace_mem_unitaryGoodLevels`.

## Origin

That a regular semisimple element has unit discriminant at almost every place, so that the
unramified computation of orbital integrals applies at almost every place of a global orbital
integral, is the standard fact used for the unitary group in the comparison of trace formulas. The
module derives it for the rational unitary group of the datum from the Library's coset condition
`isTwistedCosetCondition_unitaryLevel` at unramified primes and the gluing
`isTwistedCosetCondition_awayUnit`.
