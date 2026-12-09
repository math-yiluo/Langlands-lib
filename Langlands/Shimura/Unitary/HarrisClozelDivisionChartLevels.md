# The Harris division group over `ℚ` at good primes

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionChartLevels` studies the Harris
division group, presented over `ℚ`, at finite places of `ℚ` with an unramified chart. It defines
the level given by such a chart, shows that it is compact and open when the chart is integral in
a rational basis of `A`, and, at a rational prime `p` unramified in the CM field, proves the
twisted coset condition for this level at points with integral twisted-regular coordinates and
computes the twisted orbital integral of the indicator of the level as a volume quotient. It also
shows that charts integral in one fixed rational basis of `A` exist at all but finitely many
primes.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E F A n` a central simple unitary datum ([`CMData`](CMData.md)),
with `A` a `ℚ`-algebra compatibly with `E` and `F`. `G_ℚ = divisionRationalGroup D` is the unit
group scheme of `A` over `ℚ` for the rational basis `D.rationalBasis`, and
`divisionRationalLocalTwist D v` is its twist `y ↦ σ_v(y)⁻¹` on `G_ℚ(ℚ_v)`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)). Here
`G_ℚ(ℚ_v) = PlaceGroupPoints ℚ G_ℚ v` ([`AdelicGroupLocalPoints`](../../Global/AdelicGroupLocalPoints.md))
and `FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis` identifies it with `(ℚ_v ⊗_ℚ A)ˣ`.

For a finite place `q` of `ℚ`, `c : UnramifiedChart D.toSecondKindInvolution q n` is an
unramified chart ([`KottwitzChart`](KottwitzChart.md)): an isomorphism
`chartEquiv c.charts : ℚ_q ⊗_ℚ A ≃ ∏_{w ∣ q} M_n(F_w)` over the places `w` of `F` above `q`.
For a prime number `p`, `rationalPrimePlace p` is the corresponding finite place of `ℚ`;
`LinearPoints F n p = ∏_{w ∣ p} GL_n(F_w)` and its level `linearLevel F n p = ∏_{w ∣ p} GL_n(O_w)`
are those of [`UnitarySphericalFundamentalLemma`](UnitarySphericalFundamentalLemma.md), as is
`chartTwist c`, the twist of `LinearPoints F n p` transported by a chart `c` at
`rationalPrimePlace p`.

## Results

### Transport of coset conditions

`isTwistedCosetCondition_comap e he h`: for groups `G`, `H`, an isomorphism `e : G ≃* H` with
`e (θ x) = θ' (e x)` for all `x`, and `δ : G`, the twisted coset condition
`IsTwistedCosetCondition θ' (e δ) K` ([`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md))
implies `IsTwistedCosetCondition θ δ (e ⁻¹' K)`.

### The chart level at a finite place

Let `c` be an unramified chart at a finite place `q` of `ℚ`.

- `divisionChartOrder D c` is the subring of `ℚ_q ⊗_ℚ A` sent by the chart into the integral
  matrices `∏_{w ∣ q} M_n(O_w)` (`integralMatrices`).
- `divisionRationalChartLevel D c` is the subgroup of `G_ℚ(ℚ_q)` of points whose coordinates in
  `(ℚ_q ⊗_ℚ A)ˣ` are units of `divisionChartOrder D c` (`mem_divisionRationalChartLevel_iff`).

### Topology

The algebras `ℚ_v ⊗_ℚ A` carry their module topologies over `ℚ_v`; these, and the continuity of
addition they give, are local instances of the module. For a basis `b` of `A` over `ℚ` indexed
by a finite type, `c.isIntegralIn b` ([`KottwitzGoodPrimesAdelic`](KottwitzGoodPrimesAdelic.md))
states that the chart sends `x` to integral matrices exactly when the coordinates of `x` in the
basis `b` scalar-extended to `ℚ_q` lie in the integers of `ℚ_q`.

- `mem_divisionChartOrder_iff hc`: with `hc : c.isIntegralIn b`, the chart order is the set of
  elements whose `b`-coordinates lie in the integers of `ℚ_q`.
- `isOpen_divisionChartOrder hc`, `isCompact_divisionChartOrder hc`: with `hc`, the chart order
  is open and compact in `ℚ_q ⊗_ℚ A`.
- `isOpen_divisionRationalChartLevel hc`, `isCompact_divisionRationalChartLevel hc`: with `hc`,
  the chart level is open and compact in `G_ℚ(ℚ_q)`.
- `divisionRationalPlace_locallyCompactSpace hc`: with `hc`, `G_ℚ(ℚ_q)` is locally compact.
- `divisionRationalPlace_secondCountableTopology v`: `G_ℚ(ℚ_v)` is second countable at every
  finite place `v` of `ℚ`.

### Matrix coordinates and the coset condition at a prime

Let `p` be a prime number and `c` an unramified chart at `rationalPrimePlace p`.

- `divisionRationalChartUnits D c : G_ℚ(ℚ_p) ≃* LinearPoints F n p` is the coordinate
  isomorphism `G_ℚ(ℚ_p) ≃ (ℚ_p ⊗_ℚ A)ˣ` followed by the units of `chartEquiv c.charts`.
  `linearUnit_divisionRationalChartUnits` states that `linearUnit c` sends these coordinates back
  to the coordinates in `(ℚ_p ⊗_ℚ A)ˣ`.
- `divisionRationalChartUnits_localTwist`: the coordinates of
  `divisionRationalLocalTwist D (.inr (rationalPrimePlace p)) y` are
  `chartTwist c (divisionRationalChartUnits D c y)`.
- `mem_divisionRationalChartLevel_iff_linearLevel`: `y` lies in the chart level exactly when
  `divisionRationalChartUnits D c y ∈ linearLevel F n p`.
- `isTwistedCosetCondition_divisionRationalChartLevel hunr hy`: if `F` is unramified at
  `rationalPrimePlace p` and the coordinates of `y` satisfy `IsIntegralTwistedRegular c`
  ([`PadicTwistedChartCoset`](PadicTwistedChartCoset.md)), then the twisted coset
  condition holds for `y`, the local twist and the chart level.
- `divisionRationalLocalTwist_mem_chartLevel`: the local twist maps the chart level into itself.

### The unit twisted orbital integral

`twistedOrbitalIntegral_divisionRationalChartLevel hunr hc hy μG μC ν hν`: let `F` be
unramified at `rationalPrimePlace p`, `hc : c.isIntegralIn b` for a rational basis `b`, and
`y ∈ G_ℚ(ℚ_p)` with coordinates satisfying `IsIntegralTwistedRegular c`. Let `C` be the twisted
centralizer of `y` for the local twist, with Borel measurable structures on `G_ℚ(ℚ_p)`, on `C`
and on the left quotient `C \ G_ℚ(ℚ_p)`. Let `μG` be a Haar measure on `G_ℚ(ℚ_p)`, `μC` a regular
right-invariant Haar measure on `C`, and `ν` a measure on the quotient with
`IsCompatible C μG μC ν`. Then the twisted orbital integral at `y`, for the local twist and `ν`,
of the indicator of the chart level `K` is `(μG(K) / μC(C ∩ K)).toReal`, where `C ∩ K` is the
preimage of `K` in `C`.

### Integral charts at almost all primes

- `eventually_integralUnramifiedChart D`: for all but finitely many finite places `q` of `ℚ`,
  `F` is unramified at `q` and some unramified chart at `q` is integral in the rational basis
  `(integralBasis F).smulTower (Module.finBasis F A)` of `A`.
- `exists_finset_integralUnramifiedChart D`: there is a finite set `S` of natural numbers such
  that the same holds at `rationalPrimePlace p` for every prime `p ∉ S`.

## Proofs

`isTwistedCosetCondition_comap` pulls back the decomposition `x = c' k` along `e`.
`divisionRationalChartUnits_localTwist` rewrites `chartTwist c` through `linearUnit c` and uses
`affinePointsEquiv_divisionRationalLocalTwist`. The chart order is the preimage of the
integral matrices, so the chart level is the preimage of `linearLevel` under the matrix
coordinates. The coset condition is then `isTwistedCosetCondition_comap` applied to `isTwistedCosetCondition_chartTwist_linearLevel`
([`PadicTwistedChartCoset`](PadicTwistedChartCoset.md)), and the twist preserves the level by
`chartTwist_mem_linearLevel` ([`LinearLevelUnitTwistedOrbital`](LinearLevelUnitTwistedOrbital.md)).

For the topology, the coordinates in `b.baseChange ℚ_q` form a homeomorphism
`ℚ_q ⊗_ℚ A ≃ₜ (I → ℚ_q)`, since linear maps between module topologies are continuous. With
`hc`, the chart order is the preimage of the product of the integers of `ℚ_q`, which is open and
compact. The chart level is the preimage of the units of the chart order under
`FiniteAlgebraUnits.affinePointsContinuousEquiv`; the units of an open (compact) submonoid of a
topological ring are open (compact), the latter by `Submonoid.units_isCompact`, using that
`ℚ_q ⊗_ℚ A` is Hausdorff through the coordinate homeomorphism. Local compactness follows from a
compact neighbourhood of the identity. Second countability is transported from
`ℚ_v ⊗_ℚ A ≅ ℚ_v^I` to its units and then to `G_ℚ(ℚ_v)`.

The orbital integral is `twistedOrbitalIntegral_unit_of_coset`
([`UnitTwistedOrbitalCoset`](../../TraceFormula/UnitTwistedOrbitalCoset.md)) applied to the
continuous local twist, the compact open chart level, the coset condition above and the fact
that `y` lies in the level (the first part of `IsIntegralTwistedRegular`).

`eventually_integralUnramifiedChart` repeats the argument of `kottwitzGoodPrimesCofinite`
([`KottwitzGoodPrimesProof`](KottwitzGoodPrimesProof.md)): outside finitely many places, `F` is
unramified, `2⁻¹` and the coefficients of the involution on `Module.finBasis F A` are integral,
and integral split charts exist, so `exists_integralUnramifiedChart` gives an integral chart,
and `integralCoordinates_iff_places` compares integrality at the places of `F` above `q` with
integrality of the rational coordinates. `exists_finset_integralUnramifiedChart` takes `S` to be
the image of the finite exceptional set of places under `Rat.HeightOneSpectrum.primesEquiv`.

## Scope

The level and the integral are local, at one prime. The module does not prove that a rational
point of `G_ℚ` has integral twisted-regular coordinates at almost all primes, and it does not
compare the chart level with a level coming from a lattice in `A` or from the basis
`D.rationalBasis`. The linter option `linter.overlappingInstances` is switched off for
`twistedOrbitalIntegral_divisionRationalChartLevel`, whose instance arguments make that linter's
search time out.

## Origin

At a prime `p` with an unramified chart, `ℚ_p ⊗_ℚ A ≅ ∏_{w ∣ p} M_n(F_w)`, and the chart level
is the standard maximal compact subgroup `∏_{w ∣ p} GL_n(O_w)` in these coordinates. That the
twisted orbital integral of the indicator of such a level at an integral twisted-regular point is
a volume quotient is the standard computation at unramified places in comparisons of twisted
trace formulas. The module derives it for the group over `ℚ` by transporting the Library's
results for `∏_{w ∣ p} GL_n(F_w)` (`isTwistedCosetCondition_chartTwist_linearLevel`,
`twistedOrbitalIntegral_unit_of_coset`) through the chart. The existence of integral charts at
almost all primes is the argument of the Library's `kottwitzGoodPrimesCofinite`, stated here for
the charts themselves.
