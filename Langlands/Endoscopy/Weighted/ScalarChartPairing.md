# Integral pairings in aligned torus charts

Let $E/F$ be an extension of nonarchimedean local fields. Consider two
ordinary charts for aligned Levi groups, with corresponding toral vectors
under an $F$-isomorphism $j$ of separable closures. Suppose the chosen
rational base vectors agree after extension and conjugation by $n$ in
the upper Levi. Take an isomorphism $a$ from the scalar extension of
the first centralizer torus to the second which lies over that conjugated
identification of the Levi groups.

`OrdinaryChart.fieldCoordinates` is the additive map sending cocharacters
over an intermediate field to their coordinates in the abstract lattice
after extension to the separable closure.
For a common intermediate field $P$ over $E$ whose two embeddings agree
under $j$, `TorusAlignment.chart_coordinates` identifies the two elements
of the abstract cocharacter lattice obtained from any cocharacter of the
first centralizer over $P$. One extends the cocharacter to the first
separable closure and takes its coordinates there. The other transports
it by `ScalarTorusCup.factor` for $a$ over $P$, extends to the second
separable closure and takes the second chart's coordinates. The field
$P$ need not itself split either torus for this equality.

## Proof

This is a consequence of functoriality of the character pairing and the
pointwise comparison in `ScalarChartPoints`. The two tower maps from the
upper geometric point to the lower base are equal. Substituting their
common composite in the definition of the tower isomorphism identifies
the character used in `TorusAlignment.weight` with extension followed by
transport along the reference torus isomorphism. Both operations preserve
the pairing. Conjugation in each chart pulls back the weight by composition,
so pairing the pulled-back weight is the same as pairing the original
weight with the conjugated cocharacter.

The equality `TorusAlignment.chart_adjoint` follows by transporting the
adjoint action of the first conjugator and using equality of pinned tangent
vectors. This supplies the comparison of conjugators required by
`ScalarPoints.chart_pairing`. The pinned torus inclusion is a monomorphism
because it is closed after faithfully flat extension to the separable
closure and the groups are affine. The field $P$ contains the infinite
local field $F$. Thus the pointwise comparison gives equality for each
pinned weight, and the preceding identities turn it into equality for
the chart weights. The perfect pairing of the abstract datum separates
the two cocharacter coordinates.
