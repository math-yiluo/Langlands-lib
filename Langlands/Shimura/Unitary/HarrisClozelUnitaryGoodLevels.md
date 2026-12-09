# Good levels of the rational unitary group of a Harris division datum

The module `Langlands.Shimura.Unitary.HarrisClozelUnitaryGoodLevels` transports the good levels
of the unit group `G_ℚ` of a central simple unitary datum to its rational unitary group `G₀`,
which is a closed subgroup of `G_ℚ`. The levels of `G₀` obtained this way are the hyperspecial
subgroups `unitaryLevel c` for the same charts `c` that define the good levels of `G_ℚ`, so the
two groups use matching levels at every good place.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum ([`CMData`](CMData.md)).
`G_ℚ = divisionRationalGroup D` is the unit group scheme of `A` over `ℚ` in the basis
`D.rationalBasis` ([`HarrisClozelDivisionRationalPlaces`](HarrisClozelDivisionRationalPlaces.md)),
and `G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group, the kernel of the
multiplier on the similitude group `D.rationalGroupScheme`
([`UnitaryGroupScheme`](UnitaryGroupScheme.md)). For a place `v` of `ℚ`, `G(ℚ_v)` denotes
`PlaceGroupPoints ℚ G v` ([`AdelicGroupLocalPoints`](../../Global/AdelicGroupLocalPoints.md)).

`divisionGoodLevels D` are the good levels of `G_ℚ`: the chart level of the chosen chart
`divisionGoodChart D hq` at a good finite place `q` (`IsDivisionGoodPlace D q`) and the whole group
elsewhere ([`HarrisClozelDivisionGoodLevels`](HarrisClozelDivisionGoodLevels.md)).
`divisionBadPlaces D` is the finite set made of the infinite place and the finite places that are
not good ([`HarrisClozelDivisionAwayUnits`](HarrisClozelDivisionAwayUnits.md)). For a chart `c`
at `q`, `unitaryLevel c` is the subgroup of points of `G₀(ℚ_q)` whose image in the similitude
group lies in the level of `c` ([`UnitaryUnramifiedBaseChange`](UnitaryUnramifiedBaseChange.md)).
For a finite set `T` of places, `awayKernel ℚ G T` is the subgroup of `G(𝔸_ℚ)` of points trivial
at `T`, and `awayUnitSubgroup U` its subgroup of points whose components outside `T` lie in `U`
([`AdelicOrbitalSplit`](../../TraceFormula/AdelicOrbitalSplit.md)).

## Results

### The inclusion

- `unitaryDivisionInclusion D : G₀ ⟶ G_ℚ` (definition): the inclusion
  `D.rationalUnitaryInclusion` of `G₀` in the similitude group followed by
  `toAlgebraUnits`, which forgets the multiplier.
- `isClosedSubgroup_unitaryDivisionInclusion D`: it is a closed immersion; also registered as an
  instance.
- `affinePointsEquiv_unitaryDivisionInclusion D S x`: for a `ℚ`-algebra `S` and a point `x` of `G₀`
  over `S`, the coordinates in `(S ⊗_ℚ A)ˣ` of its image in `G_ℚ` are the unit
  `D.rationalUnitaryAffinePointsEquiv S x`.
- `affinePointsEquiv_unitaryDivisionInclusion_inr D q x`: at a finite place `q`, these coordinates
  are the unit of the image `D.unitaryLocalInclusion q x` of `x` in the similitude group.

### Good levels

- `unitaryGoodLevels D : ∀ v : Place ℚ, Subgroup (G₀(ℚ_v))` (definition): the preimage of
  `divisionGoodLevels D v` under `G₀(ℚ_v) → G_ℚ(ℚ_v)`; `mem_unitaryGoodLevels` unfolds it.
- `unitaryGoodLevels_of_isDivisionGoodPlace D hq`: at a good place `q`, it equals
  `unitaryLevel (divisionGoodChart D hq)`.
- `isUniformlyIntegral_unitaryGoodLevels D`: the family is uniformly integral.
- `isOpen_unitaryGoodLevels D v`: every good level is open.
- `isCompact_unitaryGoodLevels D hq`: the good level at a good place is compact.
- `eventually_atPlace_mem_unitaryGoodLevels D y`: the components of an adelic point `y` of `G₀`
  lie in the good levels at all but finitely many finite places.

### Away from a finite set

- `isOpen_forall_atPlace_mem_unitaryGoodLevels D T`: for every set `T` of places, the adelic
  points of `G₀` whose components outside `T` lie in the good levels form an open set.
- `unitaryAwayUnits D T : OpenSubgroup (awayKernel ℚ G₀ T)` (definition), for a finite set `T`:
  the points of `G₀(𝔸_ℚ)^T` whose components outside `T` lie in the good levels;
  `mem_unitaryAwayUnits` unfolds it and `coe_unitaryAwayUnits` identifies its subgroup with
  `awayUnitSubgroup (unitaryGoodLevels D)`.
- `isCompact_unitaryAwayUnits D hT`: it is compact when `divisionBadPlaces D ⊆ T`.

## Proofs

`isClosedSubgroup_unitaryDivisionInclusion` composes the closed immersions
`unitaryInclusion_isClosedImmersion` and `toAlgebraUnits_isClosedImmersion`; the second needs `A`
nontrivial, which holds because `A` has dimension `n²` over `F` with `n > 1`.
`affinePointsEquiv_unitaryDivisionInclusion` writes the image as the image under `toAlgebraUnits`
of the similitude `x ≫ D.rationalUnitaryInclusion`, computes `toAlgebraUnits` on points through
`Corepresented.groupSchemeMap_affinePoints`, and identifies the similitude with the unitary point
by `rationalUnitaryAffinePointsEquiv_inclusion`.

`unitaryGoodLevels_of_isDivisionGoodPlace`: a point lies in the chart level of `G_ℚ` when its
coordinates are units of the chart order, and in `unitaryLevel c` when the unit of its image in
the similitude group has chart coordinates that are integral units; by the previous result these
are the same condition.

`isUniformlyIntegral_unitaryGoodLevels` is `IsUniformlyIntegral.comap_of_closedSubgroup` applied
to `isUniformlyIntegral_divisionGoodLevels` and the closed immersion. Openness of the levels is
continuity of `G₀(ℚ_v) → G_ℚ(ℚ_v)` and `isOpen_divisionGoodLevels`; compactness at a good place
uses that this map is a closed embedding (`isClosedEmbedding_affinePointsTarget`) and
`isCompact_divisionGoodLevels`.

`isOpen_forall_atPlace_mem_unitaryGoodLevels` is the preimage under the continuous adelic map
`G₀(𝔸_ℚ) → G_ℚ(𝔸_ℚ)` of the open set of `isOpen_forall_atPlace_mem_divisionGoodLevels`, since local
components commute with that map (`atPlace_map`). `eventually_atPlace_mem_unitaryGoodLevels`
applies `eventually_atPlace_mem_divisionGoodLevels` to the image of `y` in the same way.
`isCompact_unitaryAwayUnits` is `isCompact_awayUnitSubgroup`: outside `T` every place is a good
finite place, where the level is compact.

## Scope

- The levels at the infinite place and at finite places that are not good are the whole group.
- The twisted coset condition for `G₀` at good places is not proved here.

## Origin

At almost every prime a unitary group over a number field has the hyperspecial subgroup given by
an unramified chart, and these subgroups form the compact open subgroup of the adelic points away
from a finite set of places used in the trace formula; the module obtains them for the rational
unitary group of the datum as preimages of the good levels of the unit group, so that both groups
use the same chart at each good place. Uniform integrality, openness and compactness follow from
the closed immersion of `G₀` in `G_ℚ` and the corresponding results for `G_ℚ`.
