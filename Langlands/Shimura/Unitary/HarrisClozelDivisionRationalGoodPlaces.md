# Rational points of the Harris division group at almost all places

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces` shows that a
rational point of the Harris division group whose twisted norm is regular behaves as an
unramified point at all but finitely many finite places of `ℚ`: there it lies in the good level
and satisfies the twisted coset condition for that level. On the way it proves a separability
criterion over a local subring by resultants and computes the characteristic polynomials of the
matrix coordinates of a rational point.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E F A n` a central simple unitary datum ([`CMData`](CMData.md)),
with `A` a `ℚ`-algebra compatibly with `E` and `F`. `σ = D.rationalInvolution` is the involution
of `A` as a `ℚ`-algebra. `G_ℚ = divisionRationalGroup D` is the unit group scheme of `A` over `ℚ`
for the basis `D.rationalBasis`, `G_ℚ(ℚ_v) = PlaceGroupPoints ℚ G_ℚ v` for a place `v` of `ℚ`,
`FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis` identifies `G_ℚ(ℚ_v)` with
`(ℚ_v ⊗_ℚ A)ˣ`, and `divisionRationalLocalTwist D v` is the twist `y ↦ σ(y)⁻¹` of `G_ℚ(ℚ_v)`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)).

For a finite place `q` of `ℚ`, an unramified chart `c` at `q` ([`KottwitzChart`](KottwitzChart.md))
gives `chartEquiv c.charts : ℚ_q ⊗_ℚ A ≅ ∏_{w ∣ q} M_n(F_w)`, with components
`c.charts w : F_w ⊗_F A ≅ M_n(F_w)`. The good places, the chosen charts and the good levels
`divisionGoodLevels D` are those of
[`HarrisClozelDivisionGoodLevels`](HarrisClozelDivisionGoodLevels.md); at a rational prime `p`,
`divisionRationalChartUnits D c` gives matrix coordinates and `IsIntegralTwistedRegular` is the
integrality and regularity condition of the twisted coset condition
([`HarrisClozelDivisionChartLevels`](HarrisClozelDivisionChartLevels.md),
[`PadicTwistedChartCoset`](PadicTwistedChartCoset.md)).

`reducedCharpoly F A a` is the reduced characteristic polynomial of `a ∈ A` over `F`
([`ReducedCharpoly`](../../Algebra/ReducedCharpoly.md)); `P.resultant Q` is Mathlib's resultant
with the default degrees `P.natDegree`, `Q.natDegree`, and `integralMatrixOf O g hg` is the
matrix over a subring `O` of a matrix `g` with entries in `O`
([`IntegralCentralizerCoset`](../../TraceFormula/IntegralCentralizerCoset.md)).

## Results

### Resultants

- `separable_charpoly_integralMatrixOf O g hg h0 h2`: for a field `L`, a local subring `O` and
  `g ∈ M_n(L)` with entries in `O`, if `r = resultant(χ_g, χ_g')` is nonzero and `r⁻¹ ∈ O`,
  then the characteristic polynomial of `g` computed over `O` is separable.
- `resultant_derivative_map hφ P`: for an injective ring map `φ`,
  `resultant(φ(P), φ(P)') = φ(resultant(P, P'))`.
- `resultant_derivative_ne_zero hm hP`: over a field, a monic separable polynomial has nonzero
  resultant with its derivative.

### Rational points at a place

- `divisionRationalLocalPoint D v : Aˣ →* G_ℚ(ℚ_v)`: the point with coordinates `1 ⊗ a`
  (`affinePointsEquiv_divisionRationalLocalPoint`,
  `coe_affinePointsEquiv_divisionRationalLocalPoint`).
- `divisionRationalLocalPoint_mul_localTwist D v a`: for `y` the point of `a`,
  `y · θ_v(y)` is the point of the twisted norm `σ.twistedNorm a = a σ(a)⁻¹`.
- `charpoly_chartEquiv_divisionRationalLocalPoint D c a w`, assuming `A` central simple over
  `F`: the characteristic polynomial of the component at `w ∣ q` of the matrix coordinates of the
  point of `a` is the image in `F_w[X]` of `reducedCharpoly F A a`.
- `exists_eq_rationalPrimePlace q`: every finite place of `ℚ` is `rationalPrimePlace p` for a
  prime `p`.

### Almost all places

- `eventually_divisionRationalLocalPoint_mem_divisionGoodLevels D a`: for all but finitely many
  finite places `q`, the point of `a` in `G_ℚ(ℚ_q)` lies in `divisionGoodLevels D (.inr q)`.
- `eventually_isTwistedCosetCondition_divisionGoodLevels D a hreg`, assuming `A` central simple
  over `F` and `hreg`: the reduced characteristic polynomial of `σ.twistedNorm a` over `F` is
  separable. For all but finitely many finite places `q`, the point `y` of `a` in `G_ℚ(ℚ_q)` lies
  in `U = divisionGoodLevels D (.inr q)` and satisfies the twisted coset condition
  `IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q)) y U`: every `x` with
  `x⁻¹ y θ(x) ∈ U` is `c k` with `c` in the twisted centralizer of `y` and `k ∈ U`.

## Proofs

`separable_charpoly_integralMatrixOf`: let `χ` be the characteristic polynomial over `O`. Its
image in `L[X]` is `χ_g` (`Matrix.charpoly_map`), and the inclusion `O → L` is injective, so it
preserves degrees and carries `resultant(χ, χ')` to `r`. Hence `resultant(χ, χ')` has inverse
`r⁻¹ ∈ O` and is a unit; for the monic `χ` this makes `χ` and `χ'` coprime
(`isUnit_resultant_iff_isCoprime`), which is separability. `resultant_derivative_map` uses
`derivative_map`, `natDegree_map_eq_of_injective` and `resultant_map_map`;
`resultant_derivative_ne_zero` is `isUnit_resultant_iff_isCoprime` over a field.

`divisionRationalLocalPoint_mul_localTwist` compares coordinates: the scalar extension of `σ`
sends `1 ⊗ a⁻¹` to `1 ⊗ σ(a⁻¹)`. `charpoly_chartEquiv_divisionRationalLocalPoint`: the
decomposition over the places above `q` sends `1 ⊗ a` to `1 ⊗ a` at `w`
(`PlaceTensor.placeTensorEquiv_tmul`), `reducedDegree F A = n` by the dimension of `A`, and
`reducedCharpoly_map_chart` for the chart `c.charts w` reindexed to `Fin (reducedDegree F A)`
gives the polynomial (`Matrix.charpoly_reindex`).

`eventually_divisionRationalLocalPoint_mem_divisionGoodLevels`: the coordinates of `a` and
`a⁻¹` in the basis `divisionIntegralBasis F A` are finitely many rationals, integral at almost
every place (`eventually_integralCoefficients`). At a good place where they are integral, the
coordinates `1 ⊗ a` and `1 ⊗ a⁻¹` of the point and its inverse lie in the chart order of the
chosen chart, which is integral in that basis (`mem_divisionChartOrder_iff`), so the point lies
in the chart level.

`eventually_isTwistedCosetCondition_divisionGoodLevels`: let `N = σ.twistedNorm a` and
`r = resultant(P, P')` for `P = reducedCharpoly F A N`; `r ≠ 0` by separability. Take `q` good,
with the point of `a` in the good level, and with `r⁻¹` integral at every place `w ∣ q`
(`eventually_all_placesAbove`, cofinitely many `q`). Write `q = rationalPrimePlace p`. The
matrix coordinates `δ` of the point lie in `∏_{w ∣ p} GL_n(O_w)`
(`mem_divisionRationalChartLevel_iff_linearLevel`), and so does the twisted norm
`δ θ(δ)` (`chartTwist_mem_linearLevel`). By `divisionRationalChartUnits_localTwist` and
`divisionRationalLocalPoint_mul_localTwist`, `δ θ(δ)` is the matrix coordinate of the point of
`N`, whose component at `w` has characteristic polynomial the image of `P`; its resultant with
its derivative is the image of `r`, and `separable_charpoly_integralMatrixOf` gives separability
over `O_w`. Thus `δ` is integral twisted-regular, and
`isTwistedCosetCondition_divisionRationalChartLevel` gives the coset condition.

## Scope

- The points are given by their coordinates `1 ⊗ a`; relating them to the components of rational
  points of the adelic group is not done here.
- Regularity is assumed through separability of the reduced characteristic polynomial of the
  twisted norm over `F`, with `A` central simple over `F`; no other notion of regularity is used.

## Origin

That a rational element is integral at almost all places, and that a regular semisimple element
has unit discriminant at almost all places, are the standard facts that make the unramified
computation apply at almost every place of a global orbital integral; in comparisons of twisted
trace formulas the global twisted orbital integral of a regular rational element factors as a
finite product times unit orbital integrals at the remaining places. The module derives these facts for the Harris division group over `ℚ` from
the chart levels and the twisted coset condition of the Library, with the discriminant expressed
as the resultant of the reduced characteristic polynomial and its derivative.
