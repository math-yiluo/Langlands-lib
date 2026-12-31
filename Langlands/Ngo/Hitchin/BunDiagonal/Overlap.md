# Imposing compatibility on affine overlaps

A `Transition` between chart rings has a pushout square of coordinate rings over the corresponding map on the base charts. `Transition.res` restricts a point by the universal property of that pushout. Its two defining equations give uniqueness, hence also compatibility with parameter changes.

`Overlaps` records a chart ring for each pair of charts and the two restriction transitions into it. `Matches` says that the restrictions of a tuple agree pairwise. For a fixed tuple, `Overlaps.equations` uses `ChartRing.agreement` and sums the finitely generated ideals over all pairs. A specialization kills the resulting ideal exactly when the specialized tuple matches.

`universal_matching` applies this operation to the universal tuple and quotients the parameter algebra by the result. A bounded matching tuple first yields a classifying map for the individual charts, then agreement lets this map descend to the quotient. Uniqueness follows from uniqueness before the quotient and surjectivity of the quotient map.
