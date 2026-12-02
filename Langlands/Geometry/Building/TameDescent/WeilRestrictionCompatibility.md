# Valuation compatibility for Weil restriction

`weilRootValuationTransport` specializes the transport of root valuations to
the rational Weil restriction equivalence and to the character and cocharacter
maps of an evaluated split torus. The relative roots, root group points and
normalizer actions use the corresponding group scheme comparisons.

The two pullback lemmas implement the compatibility in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Definition 6.1.2 and Proposition
9.11.1(1). On split-torus points the rational character value extends by the
field map, so its normalized order scales by the ramification index. On the
full centralizer the norm calculation in `WeilRestrictionCentralizer` shows
the same scaling for the character evaluation of the translation. In both
cases the division of root depths cancels the scale in the correction term.
