# Adjacent pairs over a multipliable restriction

For the normalizer products in Mœglin–Waldspurger I.6.3(13), the two
fibres above a restricted root and its double must be compared in the
ambient root datum. `DiagramAmbient.fibre` collects the roots having the
same restriction as a given root. Assume that the twist preserves the
base.

The sum of a Cartan column over this fibre is independent of the choice
of column in the fibre. Indeed, `DiagramRestrictionFibre` puts the
columns in one twist orbit and a simultaneous twist preserves the
pairing. The sum of the roots in the fibre pairs nontrivially with a
regular fixed cocharacter. Positivity of the root form on this sum,
expanded using the Cartan entries, gives `fibre_column_pos`.

A positive off-diagonal entry would make the difference a root of zero
restriction. Removing the diagonal entry 2 and one other entry from the
positive column sum therefore bounds that other entry below by −1. When
two roots in a fibre sum to a root, reducedness makes them distinct.
If their pairing were zero, reflection of their sum in either root would
give a root of zero restriction. Both Cartan entries are consequently
−1. The same reflection taking one summand to the sum gives the addition
formula for coroots.

Given a root above twice the restriction, `double_fibre_pair` uses
`positive_pair` to take the difference of two suitable translates. The
difference, with the appropriate sign, has the original restriction.
Transporting the resulting decomposition back by the twist gives the
root and coroot formulas for the specified lift of the double.
