# Composition of changes of stable Levi labels

The stable coefficient recursion in Arthur, *A stable trace formula I*,
§§5 and 7, has a proper endoscopic contribution as well as ordinary
and extended coordinates. When auxiliary choices are compared through
a third choice, all these terms must use compatible reindexings.
This module gives the composition rules for `StableLeviTests`.

`TestChange.trans` pairs tests through an intermediate test. Its
factor is the product of the two factors, and its ordinary and
extended equivalences are the composites. `Auxiliaries.trans`
composes the proper pairs and chains the equivalences for images,
ellipticity and admissibility, together with the equalities of
weights. `Related.trans` follows by induction on the first comparison.
In the paired case both comparisons at a relevant proper pair use the
same lower family for the middle case in the resolved system.

For the reverse direction, `TestChange.reverse` requires matches of
scale one for every original source test. It reverses just these
matches and uses inverse equivalences. `Auxiliaries.reverse` inverts
the equivalence on proper pairs. If the relevant child labels agree,
`related_reverse` identifies the children after reversing the fibre
map and uses reflexivity there. These extra hypotheses are specific
to reversal.
