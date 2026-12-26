# Ordinary transfer tensors at the levels of a central datum

Let \(G\) be a global K-group with central torus \(Z\), automorphic
character \(\zeta\) and transfer levels `Lv : TransferLevels G`. Let
`Lv.tests ζ` be the tests built from the levels. A tensor in
`(Lv.tests ζ).At V` has one joint archimedean block and one block for each
finite place of \(V\). This module realizes such tensors as functions on the
local height domain of a level `L` of an ordinary central datum
`A : TraceFormula.Ordinary.CentralDatum F (G.component i).G` on one global
component, and compares them with the centrally projected norm-one Hecke tests
`A.project`.

## Definitions

- `coordinates Lv ζ : DiscreteInduction.Coordinates (Lv.tests ζ) G`. The
  local label of the global component `i` at `v` is its local component index
  `(G.localization v).index i`, and its coordinates are the component
  localization `(G.localization v).component i`. These are the coordinates
  `Coordinates.source` of the spectral restrictions, for any group, levels and
  character.
- `level C i L : B.At L.V →ₗ[ℂ] (localDomain L.V A.Z → ℂ)` evaluates a tensor
  at the adelic point `ofPlaces F _ L.V y` of a point `y` of the local height
  domain, with identity coordinates outside `L.V` (`Coordinates.eval`). For a
  level `L` of a discrete system and its component `j`,
  `Coordinates.restrict L V j` is the same function. `level_tprod` gives the
  value on elementary tensors: the joint archimedean value times the values of
  the finite factors.
- `localPoints i V x` lists the coordinates at the places of `V` of an adelic
  point of the component `i`, as a point of
  `G.ComponentPoints V (G.indices V i)`. `level_eq_pointEval` proves that
  `level` agrees with the point evaluation
  `RealizedTests.LocalLabels.pointEval` of the identity labels
  `LocalLabels.ofLevels Lv ζ`. This is the realization on the local groups used
  for the geometric height domain, so the two realizations agree component by
  component. Both sides are products over the blocks, and the factors agree by
  definition.
- `ArchFits C i A`: the archimedean compact subgroup `A.D.K` of the Hecke
  data consists of the archimedean points whose coordinates at every infinite
  place lie in the archimedean level of the tests.
- `OutsideFits C i L`: the level `L.K` away from `L.V` consists of the points
  whose coordinates at every finite place outside `L.V` lie in the local level
  of the tests. In other words `L.K` is the product of the local levels
  outside `L.V`.
- `Matches Z ζ i A`: \(\zeta\) is unitary, the central subgroup `A.Z` is the
  image of the adelic points of \(Z\) in the component `i`, the character
  `A.ζ` is \(\zeta\) on it, and the norm-one and rational subgroups correspond.
  The measure `A.dz` on the central kernel occurs in the Weil integral
  formula for a Haar measure on the norm-one group and a compatible measure
  on the left quotient (`Matches.measures`, using `CompatibleMeasureExists`).
  In `matches_component` the character and subgroup conditions come from
  `DiscreteSystem`, and `DiscreteComponent.dg`, `dbar` and `compatible` give
  the measures and their compatibility. The formulation also allows the
  auxiliary group with its own torus, character and measures.

## The measure used for projection

`Matches.haar` proves that `A.dz` is Haar. A nonnegative continuous function
of compact support on the norm-one group, positive at the identity, has
positive Haar integral. Apply the Weil formula to its complexification.
Some coset must have nonzero inner integral. On this coset, the function
pulled back to the central kernel has compact support because the kernel is
closed. This gives a compact set of positive `A.dz` measure. Centrality
turns right invariance into left invariance, so every nonempty open set
has positive measure. Finiteness on compact sets is part of `CentralDatum`.

For a full centre and trivial character, `Matches.one_mem_range_of_full`
checks the normalization for the constant function one. Given a norm-one
test whose real part is nonnegative on the kernel and positive at the
identity, its integral there has positive real part. Every point of the
height domain is a central translate of the identity. By `project_mul`
and `project_normOne` the projection is constant with value that integral.
Multiplying the test by the reciprocal gives the required preimage. This
calculation assumes the indicated norm-one test.

## Statements

The following four propositions have parameters `F G Z ζ Lv`. Each
quantifies over every component `i : G.Index` and every central datum
`A : CentralDatum F (G.component i).G` satisfying `Matches Z ζ i A`.
This module states all four propositions without proving them.

- `FitsStatement`: if `Matches Z ζ i A` and `ArchFits` hold, then for every
  level `L` whose places contain the infinite places, the realization of an
  elementary tensor lies in `L.space`. So it is a continuous function on the
  local height domain with the central character of `L`, compactly supported
  modulo the centre, and its extension by the outside unit
  (`CentralFibre.extend L.V A.Z L.K A.ζ`) lies in the image of `A.project` on
  `A.D.normOne`. The second condition is a calculation with the norm-one
  restriction, the central projection and its measure.
- `CoverageStatement`: suppose `Matches` and `ArchFits` hold and some level
  has `OutsideFits`. Then for every `f : A.D.normOne` there is a finite set
  \(V_0\) such that, at every level `L` with \(V_0 \subseteq\) `L.V` that
  contains the infinite places and has `OutsideFits`, `A.project f` is the
  extension by the outside unit of a realized tensor. Since \(V_0\) depends
  only on `f` for fixed data, any such level containing the union of the
  thresholds for a finite family covers the whole family.
- `EnlargementStatement` assumes `Matches Z ζ i A`. Let `L` and `M` be
  levels of `A` with `L.V ⊆ M.V` and all infinite places in `L.V`. Assume
  `OutsideFits` for both and suppose the places of `M.V` outside `L.V` are good
  (`PlaceTests.Good`). Then extending a tensor by the local unit tests
  (`RestrictedTensor.transition (Lv.tests ζ).unit`) and realizing it at `M`,
  followed by extension by the outside unit of `M`, agrees with realizing it
  at `L` followed by extension by the outside unit of `L`. The unit tests and
  the outside units both take the value one on the level and are extended by
  the inverse central character (`LocalTestData.IsUnitTest`, `awayUnit`).
- `LevelsStatement` assumes `Matches Z ζ i A`. Suppose the levels are the chosen integral subgroups
  (`TransferLevels.IntegralOutside E`) and the places are good outside a
  finite set `E` that contains the infinite places. Then every finite
  `V ⊇ E` carries a level `L` with `L.V = V` and `OutsideFits`. This
  establishes the compatibility of levels for actual unramified data.

## Consequences proved here

Assume `hF : FitsStatement F G Z ζ Lv`, `hA : Matches Z ζ i A` and
`hK : ArchFits (coordinates Lv ζ) i A`. Each level at which we use
`realize` contains all infinite places.

- `level_mem` extends `FitsStatement` from elementary tensors to all
  tensors by induction on the tensor product. `realize hF hA hK L harch` is
  the map \(r_L\) : `(Lv.tests ζ).At L.V →ₗ[ℂ] L.space`, and `realize_apply`,
  `realize_tprod` and `adelic_realize` give its values and its extension by
  the outside unit (`CentralDatum.Level.adelic`).
- `adelic_transition` and `lift_transition` assume `EnlargementStatement`,
  `L.V ⊆ M.V`, `OutsideFits` for both levels and goodness at every added
  finite place. Under these hypotheses,
  tensor extension by the local units commutes with `L.adelic`, and therefore
  with the common section `L.lift` (`CentralDatum.Level.lift_eq`). This is the
  source hypothesis of `ProjectedTransfer.Levels.enlarges_of_lift`.
- `covers_finite` and `covers`: suppose `CoverageStatement` holds, `E`
  contains the infinite places, and every finite `V ⊇ E` carries a level `M`
  with `M.V = V` and `OutsideFits`. Then finitely many norm-one tests have a common level `L`
  with `E ⊆ L.V` and `OutsideFits`, and tests `g ∈ (realize … L …).range`
  with `A.project f = (L.adelic g).val`. The proof takes the finite sets
  \(V_0\) of `CoverageStatement` for the given tests and a level at the
  union of these sets with `E`.
- `fits`: for a discrete system `D`, if `ArchFits` holds for every
  component, the realization fits every level of `D` in the sense of
  `DiscreteInduction.Coordinates.Fits`, which the spectral restrictions use.
  The proof applies `FitsStatement` to the component levels `L.test j`, whose
  places are `L.V` (`DiscreteSystem.Level.places`). For them
  `Coordinates.restrict` is `level`, by definition.
