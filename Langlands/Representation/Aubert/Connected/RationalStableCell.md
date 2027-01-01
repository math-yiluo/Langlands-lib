# Stable lifts in both rational orientations

Work in `Langlands.Aubert.General.RationalPointFamily.Connected` with the
standard and opposite charts for $K$ and $\zeta$. Write $\chi$ for the
composition of $\zeta$ with the embedding of the maximal split torus.

* `standardStable` chooses stable lifts for the chart inducing from the
  standard parabolic. The duality sends opposite Jacquet restriction of a
  dual to the dual of standard Jacquet restriction.
* `oppositeStable` chooses the reverse orientation by using $\chi^{-1}$.

These choices are unconditional. By `standardCocharacter` the standard Levi
and unipotent radical are the rational points of the dynamic centralizer and
unipotent subgroup for $\chi$. The opposite radical has the corresponding
description for $\chi^{-1}$ by definition. The centralizer is unchanged by
inversion. This identifies all three groups for each use of
`CellChart.nonempty_stable_of_dynamic`. `rationalOppositeHaarReciprocity`
supplies the remaining character identity, commuting the factors for the
standard chart.

`standardCellComparisonOf` and `oppositeCellComparisonOf` take the general
`CellSecondAdjunctionStatement` as input. They pair these stable lifts with
`standardDual` and `oppositeDual` respectively. The corresponding integral
formulas in `Connected.InductionDual` allow application of
`Stable.nonempty_comparison`. Each resulting structure retains the prescribed
adjunction on the literal Levi, its unit equality and a scalar relating that
unit after bidual evaluation to the Frobenius chain. The two scalars need
not be identified for this construction.

`exists_standardCellAdjunction_of` and `exists_oppositeCellAdjunction_of`
extract the respective adjunctions and unit equalities on all smooth
representations of the literal Levi from the same input. Their conclusions
use `rationalStandardCellUnit` and `rationalOppositeCellUnit` directly.
These are internal specializations of `Connected.StableCell` using
`Connected.RationalCellChart`.
