# Rational cell charts

In `Langlands.Aubert.General.RationalPointFamily.Connected`, fix a connected
reductive group over a nonarchimedean local field, its maximal split torus,
a generic cocharacter, a subset $K$ of the simple roots and a standard
cocharacter $\zeta$ for $K$. Both charts use `leviRationalPointHomeomorph`
from the rational points of the standard Levi scheme to the Levi subgroup
in the rational points of the ambient group.

* `rationalStandardCellChart` uses standard induction and Jacquet restriction
  along the opposite radical defined by $\zeta$.
* `rationalOppositeCellChart` uses induction from that opposite parabolic
  and Jacquet restriction along the standard radical.

The corresponding `subgroupUnit` maps before the change of coordinates are
definitionally `rationalStandardCellUnit` and `rationalOppositeCellUnit`, as
proved by the two `_subgroupUnit` lemmas. In each case the Haar measure is
taken on the radical used for Jacquet restriction. Consequently the chart
operation `unit` transports the specified open-cell map by the Levi pullback
equivalence.

These are internal instances of `General.CellChart`. The hypotheses are
supplied by `rationalStandardCell_hypotheses` in `Connected.StandardCell`
and `rationalOppositeCell_hypotheses` in `General.RationalOppositeCellUnit`.
The compact quotient conclusion of the latter is unnecessary for the chart.
