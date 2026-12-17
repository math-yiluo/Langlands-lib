# Comparing a reduction with chosen labels

In the setting of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 4.10.2, the open obtained by imposing all component choices should
recover every given reduction at a rational parameter. This module makes
the comparison on the level of torsors.

`cutsAlong` applies the open subtorsor criterion of `OpenSubtorsor` to
`Cut.inter`. The inclusion pulled back successively along the two base
maps identifies with the inclusion for their composite by naturality of
`Descent.pullbackComparison`. This transports both the condition off the
exceptional fibres and the structure group of the resulting torsor.
`Lift` retains the open immersion, its image, and the test for the individual
labels.

For a reduction at a rational parameter, `markedPoint` uses a rational point
above an exceptional point. Such a point exists because the fibre is
nonempty and locally of finite type over the algebraically closed field.
It gives a point in the original restricted torsor by the pullback property.

`Lift.specialize` assumes that the chosen labels agree with the labels of
these points. The comparison for two successive restrictions of torsors
puts both reductions over the same target torsor. Its projection formula
shows that each chosen point lands in its prescribed open, hence in the
intersection by disjointness of the exceptional fibres. Since the map from
the constructed reduction is an open immersion, that point lifts to it.
Every test point over the same exceptional point is a translate of the
chosen point by simple transitivity. Equivariance on both sides provides
a lift of the translate. By `Cut.range_inter` this proves the whole image
inclusion. Factoring through the open immersion now gives a morphism of
torsors and therefore an isomorphism.
