# Common facets for matching normalizer coordinates

The two local fields can lie in different universes. They share a
finite residue field and an absolute based datum. The rank and prime
hypotheses are `Module.finrank ℤ D.X ≤ N` and `WaldspurgerGood N
(ringChar k)`. At fixed positions whose root values have denominator
prime to the residue characteristic, `tameCommonModel` from
`FacetTameModelAssembly` gives simultaneous reductions of both full
fixers. `TameCommonFacets.ofGrid` chooses these models while retaining
the given rational coordinates and common grid.

## From the two pinnings

`PinnedData.Matched.commonFacets` starts from matching semilinear
data. It uses `PinnedData.Matched.exists_common_grid` in
`FacetMatchedTransport` to get aligned word expansions, the weight
formulas and a single transport determined by either expansion. This
also gives rational Lie coordinates on each side and a positive
denominator prime to the residue characteristic controlling both
coordinate systems and the transport.

`TameCommonFacets.ofGrid` retains these coordinates and this
denominator. The expansions give the two normalizations by the
same words. Finiteness comes from `finiteGrade`. The reductions use
the normalized charts and the realizations of the common transport.
At an admissible pair, `Transport.Admissible.tame_roots` supplies the
denominator condition for the reductions.

For this result the components of `TameCommonFacets` serve distinct
purposes.

* `compareQuotient` compares the quotients of rational Lie lattices
  by strict lattices at every fixed position and rational depth.
  `compare_mk_iff` tests equality on the common finite grade.
* `tests_zero` in `FacetOrbitTests` gives vanishing on the two
  shallower toral orbits. At admissible pairs `grading_left` and
  `grading_right` use a single grading for nilpotent support.
  The resulting restriction of tests is `tests_congr`.
* `upper_tests` in `FacetTameTests` supplies a common grid for upper
  endpoints. `tests_closure` writes the pair of old tests as the pair
  of inflations of one function on the new grade. `nearby_tests`
  identifies the higher-weight coset with a projected singleton after
  a small increase of depth.
* `nearby_sum` in `FacetNearbySum` applies graded nilpotent raising
  when the first chart satisfies the maximal apartment condition.
  Summing the nearby singleton over lifts of the old residual group
  gives the sum for the original nilpotent singleton multiplied by
  the positive size of the higher-weight space.

## Restriction and change of torus

`TameCommonFacets.onSubsystems` takes two `Chart.Subsystem`
inclusions for the same set of roots. `FacetSubsystemTorus` supplies
placements on the original groups. `TameCommonFacets.restrict` uses
descent in the two fields, uniqueness of the restricted transport and
the lattice comparison for each inclusion. The resulting grid is the
ambient grid. `Restricts.repin` allows any other pair of placements on
the same inclusions. `repin_compare`, `repin_reductions`, `repin_grading`
and `repin_tests` describe what this change preserves.

`TameCommonFacets.movedSubsystems` treats a paired geometric change of
torus inside two corresponding subgroups. `TameCommonFacets.rechart`
applies `facetRechart` to recover the common ambient transport.
Its weight action differs from the old one by elements of the Weyl group
of the subsystem. The new ambient model and its restriction to the changed
subgroup charts use one new grid, chosen before any positions or depth.

Suppose the old and new ambient pairs are admissible at the same depth
and a rational move exists in the first field. `TameCommonFacets.across`
uses `facetAcross`, proved from `facetPairedMove`, to produce moves in
both fields. It composes
the common grade comparison with the inclusion for the new subgroup.
This gives an injective additive map from the new subgroup grade to the
old ambient grade. `Embeds.compare_iff` detects corresponding quotient
classes after these moves, and `Embeds.tests` pulls back the old tests
along both conjugated inclusions.

## Integral origins

`TestPinning.pairedFacets` takes two integral models with aligned
test pinnings and matching unramified quotient actions.
`TestPinning.pairedOrigins` supplies origins on the two models.
Applying `ofGrid` to their actual coordinates gives a common model
whose constant test at position and depth zero is the pair of integral
lattice indicators. Fullness identifies the compact groups with the
integral points. The first special base supplies the maximal apartment
for the split grading comparison. Finally `Origin.actions` identifies
the two images of the integral points in permutations of the grades
at all rational depths and proves finiteness.

For an integral `LocalLieFamily` on each side, the `pinning` field
of its integrality proof gives the corresponding integral hypothesis.
`Origin.familyTest_unit` in `FacetFamilyOrigin` identifies the test
on each class of each family after pullback to its own stabilizer
quotient. The two class sets need no identification. `familyOrigin`
also constructs a single origin from the residue cardinality, using
the original ambient pinning of an integral family.
