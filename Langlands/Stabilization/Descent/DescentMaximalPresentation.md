# Identifying the triple on the distinguished derived covers

`DescentMaximalPresentationStatement` separates two uses of the
folding calculation in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.6.1–2, pp. 375–382, as used
for the maximal term in vol. 2, VII.9.7, pp. 931–932.

For an incidence `A` of a geometric triple `U`, `original A` uses its
actual source and dual parameters. `pinned A` keeps the source fixed
and replaces the dual coefficient by one. `Covers A` describes the
downstairs root systems for the original parameters and the two based
derived covers. It specifies which root pairs correspond to the
ambient and partner roots of the row. The projection square on
cocharacters is a conclusion.

The dual norm equalities imply equality of both root sets with the
ones at the unit. In `DescentAtUnit`, the same root labels realize
the unit fold and `U` is the unique triple on these covers having the
projection square. The second clause applies this comparison to a
saturated valid cycle, using `Components` to identify its triple index
and the global datum at the same time.

For the triple `T` of a fixed presentation, `Selection` specifies its
based covers, group and torus identifications over the two downstairs
groups, and root labels at the unit. A positive rational `c` times
each factor of `T` is the corresponding fold multiplier. These are
geometric alignment hypotheses. The selected groups can be the very
same covers. `Compared` gives the cocharacter square for the specified
maps with scalar `c` on `T`, hence `U.MWEquivalent T`. On the selected
groups the geometric triple `T'` satisfies `Scaled T T' c`, so that
`T'.j.push y = c • T.j.push y`. For `c = 1` the result gives `T' = T`.
The inputs are the positive rescaling and folded cover statements.
Nothing here transports global distributions or tests along an
equivalence of triples.
