# Comparing factors in common root and geometric torus coordinates

This is a derived form of the comparison in Waldspurger W4 §5.4,
pp. 154–155, between (5) and (6). `PinnedComparisonData` works over
`SurvivingClasses` with a common set of representatives in the covering
Levi. It requires the matched expansions, a common root comparison, the
change of Lie pinning and `MatchedExpansion.DualCoordinates` on every
twist. The latter include the geometric source torus, its map to the
pinned torus, the cup pairing in its coordinates, and the restrictions
of ambient dual elements and the parameter. The character restriction to
the original Levi and neutral conjugacy are hypotheses.

`alignment` uses `DualCoordinates.transport` to identify the orbit
characters. `scalar` applies `CommonMatch.base_eq` with the resulting
pullback and the change of pinning. Thus the quotient of Lie base values
cancels, leaving the matched expansion's multiplier, independent of the
class, refining transporter and face. `compare` applies
`IntegralFamily.at_representative` with this scalar. It displays the
original group factor with the character of the conjugation to the
chart, the extra character of the chosen transporter, the projected
integral point and the Lie factor at that same representative.

On `UnitCosets`, `relative` uses `CommonPinning.relative` to remove
both extension terms. `coefficient` gives the resulting relative scalar
times the Lie factor read on any face. This still requires an evaluation
of the relative constant to obtain scalar one, and the construction of
the input diagrams and integral family is separate.
