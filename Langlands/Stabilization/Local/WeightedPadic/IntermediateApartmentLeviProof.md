# Factoring through the centralizer of an apartment direction

`intermediateApartmentLevi` proves `IntermediateApartmentLeviStatement`.
Given a cocharacter of the common torus central in the smaller group $M$,
take the Levi $H$ of `Dynamic.rationalParabolicModel` for its image in $G$.
Its inclusion $j$ is closed, $H$ is connected reductive, and $j$ represents
the dynamic centralizer.

Centrality makes the dynamic centralizer in $M$ the whole group. Functoriality
then puts the range of $M → G$ in the represented subgroup, giving the
factorization $M → H → G$. The composite of the torus map with the first
arrow is maximal split in $H$ since it is maximal split after composing
with $j$. For any cocharacter whose centralizer in $G$ is represented by
$M$, the centralizer in $H$ is the inverse image along $j$ by monicity.
`IsRepresentedBy.comap_of_comp` identifies its representing arrow with the
factor $M → H$ already constructed.

Finally, an automorphism fixing the defining cocharacter has inverse fixing
it too. Pulling back the centralizer along this inverse gives the same
subgroup functor. The two representations of that functor determine the
required automorphism of $H$ by `isoOfIsRepresentedBy`.
