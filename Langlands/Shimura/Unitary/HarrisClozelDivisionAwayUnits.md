# The Harris division group over `ℚ` away from a finite set of places

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionAwayUnits` supplies the data that
describe the Harris division group over `ℚ` away from a finite set `T` of places, as used when a
global twisted orbital integral is split into a product over `T` and the rest. The data are an
open subgroup of good units of `G_ℚ(𝔸_ℚ)^T`, compact once `T` is large enough and preserved by
the twist, and the twisted coset condition for it at rational points with regular twisted norm.
The module also computes the local components of rational points.

## Setting

`E` is a totally real number field, `F` a totally complex quadratic extension of `E`, and
`D : CentralSimpleUnitaryData E F A n` a central simple unitary datum ([`CMData`](CMData.md)),
with `A` a `ℚ`-algebra compatibly with `E` and `F`. `G_ℚ = divisionRationalGroup D` is the
unit group scheme of `A` over `ℚ` for the basis `D.rationalBasis`, with adelic points
`G_ℚ(𝔸_ℚ)`, local points `G_ℚ(ℚ_v) = PlaceGroupPoints ℚ G_ℚ v` and components
`atPlace ℚ G_ℚ v`. Its twist `divisionRationalAdelicTwist D` and the local twists
`divisionRationalLocalTwist D v` are `x ↦ σ(x)⁻¹` in coordinates, for the scalar extensions of
the rational involution `σ = D.rationalInvolution`; the comparison
`divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)` identifies the adelic points of the
division group `G_d = divisionGroup` over `F` with those of `G_ℚ`
([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)).

`divisionGoodLevels D v ⊆ G_ℚ(ℚ_v)` is the chart level of a chosen integral chart at a good finite
place `q` (`IsDivisionGoodPlace D q`) and the whole group elsewhere; `divisionIntegralBasis F A`
is the `ℚ`-basis of `A` in which the charts at good places are integral
([`HarrisClozelDivisionGoodLevels`](HarrisClozelDivisionGoodLevels.md)).
`divisionRationalLocalPoint D v a` is the point of `G_ℚ(ℚ_v)` with coordinates `1 ⊗ a` for a unit
`a ∈ Aˣ` ([`HarrisClozelDivisionRationalGoodPlaces`](HarrisClozelDivisionRationalGoodPlaces.md)).

For a finite set `T` of places, `awayKernel ℚ G_ℚ T = G_ℚ(𝔸_ℚ)^T` is the subgroup of adelic points
trivial at `T`; `awayUnitSubgroup U` is its subgroup of points whose components outside `T` lie
in given local subgroups `U v`, and `awayKernelTwist` restricts a placewise twist to it
([`AdelicOrbitalSplit`](../../TraceFormula/AdelicOrbitalSplit.md)). The twisted coset condition
`IsTwistedCosetCondition θ δ K` says that every `x` with `x⁻¹ δ θ(x) ∈ K` is `c k` with `c` in
the twisted centralizer of `δ` and `k ∈ K`.

## Results

### Regular coordinate functions

- `exists_unitCoordinate_regularFunctions b b'`: for a basis `b : Module.Basis (Fin m) k A` of a
  finite-dimensional algebra over a field `k` and any `k`-basis `b'` of `A`, there are regular
  functions `a (e, i)` on the unit group scheme `FiniteAlgebraUnits.groupScheme b` whose value at
  a point `p ∈ G(R)` is the `i`-th coordinate in the basis `b'.baseChange R` of the unit of
  `R ⊗_k A` attached to `p` (`e = true`) or of its inverse (`e = false`).

### Good levels

- `isOpen_divisionGoodLevels D v`: every good level is open.
- `isCompact_divisionGoodLevels D hq`: the good level at a good place is compact.
- `divisionRationalLocalTwist_mem_divisionGoodLevels D v hy`: the local twist preserves every
  good level.
- `divisionRationalAdelicTwist_atPlace D y v`: the component at `v` of the twist of `y` is the
  local twist of the component at `v` (the placewise property in the argument order taken by
  `awayKernelTwist`).

### Good units away from `T`

- `isOpen_forall_atPlace_mem_divisionGoodLevels D T`: for every set `T` of places, the adelic
  points whose components outside `T` lie in the good levels form an open subset of
  `G_ℚ(𝔸_ℚ)`.
- `divisionAwayUnits D T`, for a finite set `T`: the open subgroup of `G_ℚ(𝔸_ℚ)^T` of points
  whose components outside `T` lie in the good levels (`mem_divisionAwayUnits`); as a subgroup it
  is `awayUnitSubgroup (divisionGoodLevels D)` (`coe_divisionAwayUnits`).
- `divisionBadPlaces D`: the finite set of places of `ℚ` made of the infinite place and the
  finite places that are not good (`inl_mem_divisionBadPlaces`); a place outside it is a good
  finite place (`exists_isDivisionGoodPlace_of_not_mem`).
- `isCompact_divisionAwayUnits D hT`: if `divisionBadPlaces D ⊆ T`, the good units of
  `G_ℚ(𝔸_ℚ)^T` form a compact set.
- `divisionAwayTwist D T`: the twist of `G_ℚ(𝔸_ℚ)^T`, the restriction of
  `divisionRationalAdelicTwist D`; it is continuous (`continuous_divisionAwayTwist`) and preserves
  the good units (`divisionAwayTwist_mem_divisionAwayUnits`).
- `exists_finset_isTwistedCosetCondition_divisionAwayUnits D a hreg`: let `A` be central simple
  over `F` and `a ∈ Aˣ` with `σ.twistedNorm a = a σ(a)⁻¹` having separable reduced characteristic
  polynomial over `F`. There is a finite set `S` of places of `ℚ` such that for every finite
  `T ⊇ S` and every `δ ∈ G_ℚ(𝔸_ℚ)^T` whose components outside `T` are the points
  `divisionRationalLocalPoint D v a`, `δ` lies in `divisionAwayUnits D T` and satisfies
  `IsTwistedCosetCondition (divisionAwayTwist D T) δ (divisionAwayUnits D T)`.

### Rational points

Here `A` is a division ring, and `divisionRationalUnitsEquiv A : G_d(F) ≃ Aˣ` identifies the
rational points of the division group with the units of `A`
([`HarrisClozelRationalFibreClasses`](HarrisClozelRationalFibreClasses.md)).

- `rcoord_divisionRationalAdelicEquiv_rational D x`: the coordinates in `(𝔸_ℚ ⊗_ℚ A)ˣ` of the
  image in `G_ℚ(𝔸_ℚ)` of a rational point `x` are `1 ⊗ a` for its unit `a`.
- `atPlace_divisionRationalAdelicEquiv_rational D v x`: the component at every place `v` of `ℚ`
  of this image is `divisionRationalLocalPoint D v a`.

## Proofs

`exists_unitCoordinate_regularFunctions` applies `exists_regularFunction_of_natural`
([`AdelicGroupCoordinateOpen`](../../Global/AdelicGroupCoordinateOpen.md)) to the coordinate maps:
they are natural in `R` because the units attached to points are
(`FiniteAlgebraUnits.affinePointsEquiv_naturality`) and so are coordinates in a scalar-extended
basis (`ReducedNorm.coordinates_naturality`).

`isOpen_divisionGoodLevels` and `isCompact_divisionGoodLevels` are `isOpen_divisionRationalChartLevel`
and `isCompact_divisionRationalChartLevel` at good places; the whole group is open.
`divisionRationalLocalTwist_mem_divisionGoodLevels` writes a good place as the place of a prime
(`exists_eq_rationalPrimePlace`) and uses `divisionRationalLocalTwist_mem_chartLevel`.

`isOpen_forall_atPlace_mem_divisionGoodLevels` is `isOpen_forall_atPlace_mem` for the regular
functions of `exists_unitCoordinate_regularFunctions` with `b' = divisionIntegralBasis F A`: at a
good place a point lies in the level exactly when the coordinates of its unit and of the inverse
unit in this basis are integral (`mem_divisionRationalChartLevel_iff`,
`mem_divisionChartOrder_iff`).

`divisionBadPlaces D` is the union of the finite range of the infinite places and the image of the
finite set of finite places that are not good (`eventually_isDivisionGoodPlace`).
`isCompact_divisionAwayUnits` is `isCompact_awayUnitSubgroup` with the uniform integrality
`isUniformlyIntegral_divisionGoodLevels` and the compactness of the levels outside `T`.
`divisionAwayTwist_mem_divisionAwayUnits` is the placewise preservation of the levels.

For `exists_finset_isTwistedCosetCondition_divisionAwayUnits`, `S` is the union of the infinite
place and the finite set of finite places where the conclusion of
`eventually_isTwistedCosetCondition_divisionGoodLevels` fails. Outside `T ⊇ S` the component of
`δ` is the point of `a`, which lies in the good level and satisfies the local coset condition
there; `isTwistedCosetCondition_awayUnit` glues the local conditions.

`rcoord_divisionRationalAdelicEquiv_rational` compares coordinates through
`divisionRationalAdelicUnits_rcoord`, `divisionAdelicTensorUnitsEquiv_rational` and
`rationalTensorAdelesEquiv_tmul`. `atPlace_divisionRationalAdelicEquiv_rational` follows from
`affinePointsEquiv_atPlace`: the projection `𝔸_ℚ → ℚ_v` sends `1 ⊗ a` to `1 ⊗ a`.

## Scope

- Regularity is assumed as separability over `F` of the reduced characteristic polynomial of the
  twisted norm, with `A` central simple over `F`.
- The module treats the division side only; it contains no statement about orbital integrals or
  Haar measures on `G_ℚ(𝔸_ℚ)^T`.

## Origin

Splitting a global (twisted) orbital integral of a rational element along a finite set `T` of
places, with the unramified unit subgroup and its coset condition outside `T`, is the standard
step in comparisons of trace formulas, used for instance in the Library's matching of global
orbital integrals for base change of `GL_n`
([`GeneralLinearBaseChangeFullMatching`](../../TraceFormula/GeneralLinearBaseChangeFullMatching.md)).
The module derives the required properties for the Harris division group over `ℚ` from the
Library's good levels, the openness criterion `isOpen_forall_atPlace_mem` and the gluing
`isTwistedCosetCondition_awayUnit`.
