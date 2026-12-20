# Restricting the parameter in the proper elliptic recursion

`InducedLieDiagram.full` uses `CentralProjection.originalSystem` for the
ambient datum and action. The tower of `CentralProjection.CorootSystem` takes
proper elliptic lifts of the trivial Levi parameter. Each outgoing summand
has the index of the fixed ambient centre in the fixed centre of its child
as denominator. `Occurring` restricts the nodes to those reached by finitely
many such steps from the full root set. `InducedLieDiagram.tower` keeps all
outgoing lifts and their indices. In particular two distinct parameters can
lead to the same child without having their summands identified.

The `InducedLieDiagram` supplies a based datum and action at every occurring
node. The roots are indexed by that subsystem, the Levi roots correspond to
the original Levi, and a `ParameterRestriction` identifies character lattices
compatibly with roots and evaluation against coroots. Its action condition
allows a Levi Weyl factor. The diagram includes the Levi conditions. The
construction assumes these realizations of the subsystems.

A local `Realization` gives ordinary unit families with standard compact
measures and the indicated topological and Haar properties. For each initial
regular parameter it also gives a torus chart and identifications of this
torus with all the rational stabilizers at the restricted parameters.
`Realization.atParameter` assembles these data into a `RegularLieTower` with
the recursion just described.

`InducedLieTowerStatement` assumes `WaldspurgerGood N (ringChar k)` and an
ambient character rank at most $N$. For two realizations and label fields
over the same finite field it asserts the following.

* Geometric support of each unit family gives geometric support of the
  assembled towers over its field.
* Matched regular parameters restrict to matched parameters everywhere in
  the recursion. The same rank bound applies at every node.
* Suppose that on integral matches each pair of unit families satisfies
  `LieUnitFamily.Compared` with trivial characters and $q=|k|$. Then the
  assembled towers satisfy `RegularLieTower.OrdinaryComparison`, which uses
  the reduction measures on the common centralizer over each field.

This is a reduction of the stable comparison to individual ordinary comparisons.
Its inputs include the local realizations and the individual facet comparisons.
The construction combines the recursion of `CentralProjection.ParameterTower`
with restriction of stable labels in `MatchingParameters` and the compact
normalization of `LocalOrbit`.
