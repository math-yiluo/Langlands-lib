# Finiteness of larger Levis in the split full even orthogonal group

Let $F$ be a p-adic field and $d\in F^\times$ a square. Consider the full group $O_{2m+2}(F)$ of the quadratic form in the even orthogonal matrix model. For any standard flag $s$, let $M$ be its standard full Levi subgroup. `SplitOrthogonalLevisStatement` says that the set of all conjugates of standard full Levi subgroups containing $M$ is finite. The conjugating elements range over the full group. The statement uses `FullParabolicStatement` to supply the standard decompositions and includes flags with a wing.

## Use and origin

For two parabolics with Levi $M$, the separating root Levis form a subset of this set. Finiteness thus applies to the product of normalizing factors in the setting of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and §A.6. A wing supplies a square root of $d$. No chamber distance hypothesis enters this finiteness statement.

The assertion is a derived matrix fact. In split coordinates, a standard Levi is the centralizer in the group of a diagonal matrix, and the source Levi contains a diagonal element of simple spectrum. Consequently a matrix defining any larger Levi by conjugation is itself diagonal. Its centralizer depends only on the partition of the coordinate indices into equal eigenvalues.
