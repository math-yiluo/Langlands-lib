# Uniformly integral good levels of the Harris division group over `ℚ`

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionGoodLevels` assembles the chart levels
of the Harris division group over `ℚ` into one family of subgroups indexed by all places of `ℚ`
and proves that this family is uniformly integral. On the way it shows that, for two bases of a
finite-dimensional vector space over a number field, integrality of coordinates in one basis
implies integrality in the other at all but finitely many finite places.

## Setting

For the change of basis, `K` is a number field, `A` a `K`-vector space, and
`b : Module.Basis I K A`, `b' : Module.Basis J K A` are bases with `J` finite (and `I` finite
for the statement at almost all places). For a commutative `K`-algebra `R`,
`b.baseChange R` is the induced `R`-basis of `R ⊗_K A`. For a finite place `v` of `K`,
`K_v = v.adicCompletion K` with ring of integers `v.adicCompletionIntegers K`.

For the levels, `E` is a totally real number field, `F` a totally complex quadratic extension of
`E`, and `D : CentralSimpleUnitaryData E F A n` a central simple unitary datum
([`CMData`](CMData.md)), with `A` a `ℚ`-algebra compatibly with `E` and `F`.
`G_ℚ = divisionRationalGroup D` is the unit group scheme of `A` over `ℚ` for the rational basis
`D.rationalBasis` ([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)),
and `G_ℚ(ℚ_v) = PlaceGroupPoints ℚ G_ℚ v` for a place `v` of `ℚ`
([`AdelicGroupLocalPoints`](../../Global/AdelicGroupLocalPoints.md)). For a finite place `q` of
`ℚ` and an unramified chart `c : UnramifiedChart D.toSecondKindInvolution q n`
([`KottwitzChart`](KottwitzChart.md)), `divisionRationalChartLevel D c` is the subgroup of points
whose coordinates are units of the chart order `divisionChartOrder D c`
([`HarrisClozelDivisionChartLevels`](HarrisClozelDivisionChartLevels.md)).

A family `U` of subgroups `U v ⊆ G_ℚ(ℚ_v)` over all places is uniformly integral
(`IsUniformlyIntegral ℚ G_ℚ U`, [`AdelicGroupLocalPoints`](../../Global/AdelicGroupLocalPoints.md))
when, for every coordinate function of the group scheme, its values on `U q` are integral at all
but finitely many finite places `q`.

## Results

### Change of basis

- `baseChange_repr_eq_sum b b' x i`: for `x ∈ R ⊗_K A`,
  `(b.baseChange R).repr x i = ∑_j (b'.baseChange R).repr x j · b.repr (b' j) i`, the
  coefficients `b.repr (b' j) i ∈ K` mapped to `R`.
- `eventually_baseChange_repr_integral b b'`: for all but finitely many finite places `v` of
  `K`, every `x ∈ K_v ⊗_K A` whose `b'.baseChange K_v`-coordinates lie in the integers of `K_v`
  has `b.baseChange K_v`-coordinates in the integers of `K_v`.

### Good places and good levels

- `divisionIntegralBasis F A`: the `ℚ`-basis `(integralBasis F).smulTower (Module.finBasis F A)`
  of `A`, products of an integral basis of `F` with an `F`-basis of `A`.
- `IsDivisionGoodPlace D q`, for a finite place `q` of `ℚ`: `F` is unramified at `q`
  (`IsUnramifiedAt q F`) and some unramified chart at `q` is integral in
  `divisionIntegralBasis F A` (`c.isIntegralIn`).
- `eventually_isDivisionGoodPlace D`: all but finitely many finite places of `ℚ` are good.
- `divisionGoodChart D hq` for `hq : IsDivisionGoodPlace D q`: a chosen unramified chart at `q`
  integral in `divisionIntegralBasis F A` (`divisionGoodChart_isIntegralIn`).
- `divisionGoodLevels D : ∀ v : Place ℚ, Subgroup (G_ℚ(ℚ_v))`: the whole group at the infinite
  place and at finite places that are not good, and the chart level
  `divisionRationalChartLevel D (divisionGoodChart D hq)` at a good finite place `q`
  (`divisionGoodLevels_of_isDivisionGoodPlace`).
- `isUniformlyIntegral_divisionGoodLevels D`: the family `divisionGoodLevels D` is uniformly
  integral.

## Proofs

`baseChange_repr_eq_sum` expands `x` in the basis `b'.baseChange R`, writes each
`1 ⊗ b' j` in the basis `b.baseChange R` through `b.repr (b' j)`, and reads off the coordinate.

For `eventually_baseChange_repr_integral`, each of the finitely many coefficients
`b.repr (b' j) i ∈ K` is a finite adèle, hence integral at all but finitely many finite places;
outside the union of these finite sets the formula of `baseChange_repr_eq_sum` writes each
`b`-coordinate as a sum of products of integral elements.

`eventually_isDivisionGoodPlace` is `eventually_integralUnramifiedChart D`.
`divisionGoodLevels_of_isDivisionGoodPlace` unfolds the definition.

For `isUniformlyIntegral_divisionGoodLevels`, the criterion `isUniformlyIntegral_of_coordinates`
([`FiniteAlgebraAdelicCoordinates`](../../Global/FiniteAlgebraAdelicCoordinates.md)) for the
scheme basis `D.rationalBasis` asks that, at almost every finite place `q`, every point of the
level and its inverse have `D.rationalBasis`-integral coordinates. At a good place `q` where the
change of basis from `divisionIntegralBasis F A` to `D.rationalBasis` preserves integrality (all
but finitely many places), a point of the chart level and its inverse lie in the chart order
(`mem_divisionRationalChartLevel_iff`), which consists of the elements with
`divisionIntegralBasis F A`-integral coordinates since the chart is integral in that basis
(`mem_divisionChartOrder_iff`); the change of basis then gives integral
`D.rationalBasis`-coordinates.

## Scope

- The levels at the infinite place and at finite places that are not good are the whole group;
  only finitely many places are affected, which uniform integrality ignores. Compactness and
  openness of the levels at good places are the statements `isCompact_divisionRationalChartLevel`
  and `isOpen_divisionRationalChartLevel` of
  [`HarrisClozelDivisionChartLevels`](HarrisClozelDivisionChartLevels.md); they are not restated
  for the family.
- The twisted coset condition at good places and the integrality of rational points at almost
  all places are not proved here.

## Origin

The family of chart levels is the standard choice of a maximal compact subgroup
`∏_{w ∣ p} GL_n(O_w)` at almost all primes for a group over a number field, used to form the
compact open subgroup of the finite adèles away from a finite set of places. Uniform integrality
is the condition under which the Library's adelic points of a group scheme accept such a family
(`IsUniformlyIntegral.compactProductLift`). The change-of-basis lemma is the elementary fact that
two lattices spanned by bases of a vector space over a number field agree at almost every place.
