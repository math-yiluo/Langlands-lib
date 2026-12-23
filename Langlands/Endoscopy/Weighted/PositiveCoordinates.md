# Combining independent families of positive coordinates

The auxiliary tori in the comparison of Mœglin–Waldspurger I.6.3(13)
can be handled in two steps, first on the support of the induced
parameters and then on its complement. `TorusEnlargement.combine`
puts two [enlargements](TorusEnlargement.md) of the same complex on a
single product of auxiliary groups. Their left terms multiply, and
their right terms form an ordered pair. Each of the two projections
with the base cochain must satisfy its own regularity condition.

`Positive` records coordinates in which the auxiliary action takes
preimages of pairs and acts on the coefficient group. The left term
is the inverse product of the coroots of the inverted representatives
evaluated on the transported coordinates. At these representatives the
right term is the inverse root evaluation on the transported point.
It is one elsewhere. `ofSigns` gives these formulas for the
[signed enlargement](SignedEnlargement.md). `Positive.sum` gives them
for a combined enlargement by splitting the product over the disjoint
union of the two index sets.

When the second family comes from [evaluation on opposite roots](RootOrientation.md),
`associate` and `unassociate` are maps of complexes after restriction
of the actions along any group homomorphism. They reassociate the
iterated enlargement and the combined one in opposite directions.
The only nontrivial equality comes from the inversion product in the
second step. Its first auxiliary coordinate is one by `inversion_onFull`,
leaving precisely the product of the two left terms in the base group.
