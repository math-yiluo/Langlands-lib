# Twisted coset conditions on a regular twisted norm fibre of the Harris division group

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionFibreCoset` extends the twisted coset
condition at good places from rational points to all points of a regular twisted norm fibre, as
needed for the orbital integrals at adelic points of such a fibre in the twisted trace formula of
the Harris division group.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum
([`CMData`](CMData.md)) and `G_ℚ = divisionRationalGroup D` the unit group scheme of `A` over
`ℚ`, with local twists `θ = divisionRationalLocalTwist D v`, adelic twist
`divisionRationalAdelicTwist D` and adelic coordinates in `(𝔸_ℚ ⊗_ℚ A)ˣ`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)).
`divisionGoodLevels D` are the good levels and `divisionIntegralBasis F A` the `ℚ`-basis of `A`
in which the charts at good places are integral
([`HarrisClozelDivisionGoodLevels`](HarrisClozelDivisionGoodLevels.md)).
`divisionRationalLocalPoint D v N` is the point of `G_ℚ(ℚ_v)` with coordinates `1 ⊗ N`
([`HarrisClozelDivisionRationalGoodPlaces`](HarrisClozelDivisionRationalGoodPlaces.md)).
For a finite set `T` of places, `divisionAwayUnits D T` is the open subgroup of good units of
`G_ℚ(𝔸_ℚ)^T` and `divisionAwayTwist D T` the twist of `G_ℚ(𝔸_ℚ)^T`
([`HarrisClozelDivisionAwayUnits`](HarrisClozelDivisionAwayUnits.md)). The twisted coset condition
`IsTwistedCosetCondition θ y K` says that every `x` with `x⁻¹ y θ(x) ∈ K` is `c k` with `c` in the
twisted centralizer of `y` and `k ∈ K`.

## Results

- `eventually_isTwistedCosetCondition_of_mul_localTwist D N hreg`: let `A` be central simple over
  `F` and `N ∈ Aˣ` with separable reduced characteristic polynomial over `F`. For all but finitely
  many finite places `q` of `ℚ`, every `y` in the good level at `q` with
  `y θ(y) = divisionRationalLocalPoint D q N` satisfies the twisted coset condition for the good
  level.
- `repr_affinePointsEquiv_atPlace D b' v y j`: the `j`-th coordinate in the basis
  `b'.baseChange ℚ_v` of the component at `v` of an adelic point `y` is the image under
  `adeleProjection ℚ v : 𝔸_ℚ → ℚ_v` of the `j`-th coordinate of its adelic coordinates.
- `eventually_atPlace_mem_divisionGoodLevels D y`: the components of every adelic point `y` of
  `G_ℚ` lie in the good levels at all but finitely many finite places.
- `IsDivisionTwistedNormFibreAway D T N δ` (definition), for a finite set `T` of places, `N ∈ Aˣ`
  and `δ ∈ G_ℚ(𝔸_ℚ)^T`: at every place `v ∉ T` the component `δ_v` satisfies
  `δ_v θ(δ_v) = divisionRationalLocalPoint D v N`, i.e. `δ` lies in the twisted norm fibre of `N`
  outside `T`.
- `exists_finset_isTwistedCosetCondition_divisionAwayUnits_of_twistedNorm D N hreg`: with `A` and
  `N` as above, there is a finite set `S` of places of `ℚ` such that for every finite `T ⊇ S` and
  every `δ ∈ divisionAwayUnits D T` with `IsDivisionTwistedNormFibreAway D T N δ`, `δ` satisfies
  `IsTwistedCosetCondition (divisionAwayTwist D T) δ (divisionAwayUnits D T)`.

## Proofs

`eventually_isTwistedCosetCondition_of_mul_localTwist` follows the proof of
`eventually_isTwistedCosetCondition_divisionGoodLevels` with the twisted norm of `y` given by
hypothesis. Let `r` be the resultant of `P = reducedCharpoly F A N` and its derivative; `r ≠ 0` by
separability (`resultant_derivative_ne_zero`). Take `q` good and with `r⁻¹` integral at every
place `w ∣ q`, and write `q = rationalPrimePlace p`. The matrix coordinates `δ` of `y` lie in
`∏_{w ∣ p} GL_n(O_w)` (`mem_divisionRationalChartLevel_iff_linearLevel`), and so does the twisted
norm `δ θ(δ)` (`chartTwist_mem_linearLevel`), which by `divisionRationalChartUnits_localTwist` and
the hypothesis is the matrix coordinate of the point of `N`. Its component at `w` has
characteristic polynomial the image of `P` (`charpoly_chartEquiv_divisionRationalLocalPoint`), so
its resultant with the derivative is the image of `r`
(`resultant_derivative_map`), and `separable_charpoly_integralMatrixOf` gives separability over
`O_w`. Thus `δ` is integral twisted-regular and `isTwistedCosetCondition_divisionRationalChartLevel`
applies.

`repr_affinePointsEquiv_atPlace` combines `affinePointsEquiv_atPlace` with the naturality of
scalar-extended coordinates (`ReducedNorm.coordinates_naturality`).

`eventually_atPlace_mem_divisionGoodLevels`: the coordinates of `y` and `y⁻¹` in the basis
`divisionIntegralBasis F A` are finitely many adeles, so their finite components are integral at
almost every place (`FiniteAdeleRing.cofinite_mem_adicCompletionIntegers`). At a good place where
they are integral, the coordinates of the component of `y` and of its inverse lie in the chart
order of the chosen chart (`mem_divisionChartOrder_iff`), so the component lies in the chart level.

For `exists_finset_isTwistedCosetCondition_divisionAwayUnits_of_twistedNorm`, `S` is the union of
the infinite place and the finite set of finite places where the conclusion of
`eventually_isTwistedCosetCondition_of_mul_localTwist` fails, and
`isTwistedCosetCondition_awayUnit` glues the local conditions outside `T`.

## Scope

- Regularity is assumed as separability over `F` of the reduced characteristic polynomial of `N`,
  with `A` central simple over `F`.
- Membership of `δ` in the good units is a hypothesis of the last theorem; for a given adelic point
  it holds once `T` contains the finitely many places of
  `eventually_atPlace_mem_divisionGoodLevels` where it fails.

## Origin

That an element with regular semisimple norm has unit discriminant at almost all places, and that
an adelic point is integral at almost all places, are the standard facts that let the unramified
computation apply at almost every place of a global twisted orbital integral. The module derives
them for the Harris division group over `ℚ` from the Library's chart levels, the twisted coset
condition `isTwistedCosetCondition_divisionRationalChartLevel` and the gluing
`isTwistedCosetCondition_awayUnit`.
