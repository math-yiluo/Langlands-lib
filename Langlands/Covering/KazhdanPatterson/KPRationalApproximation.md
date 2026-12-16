# Rational matrices for simultaneous local orbital tests

`kpRationalApproximation` proves `KPRationalApproximationStatement`. Let $K$
be a number field, $n$ a natural number, and $S$ a finite set of finite
places. For each $v$ in $S$ take an open subset $U_v$ of $\mathrm{GL}_n(K_v)$
containing a matrix of determinant one. Then some $q\in\mathrm{SL}_n(K)$
maps into $U_v$ at every $v$ in $S$ and into $\mathrm{GL}_n(\mathcal O_v)$
at every finite place outside $S$. The latter condition includes integrality
of the inverse.

This is an internal form of strong approximation suited to choosing one
rational orbit for several local tests with integral level elsewhere.
View the diagonal image of the rational special linear group inside the
finite adelic general linear group and take its closure. The root maps
are continuous, since the transvection and its inverse have entries
polynomial in the parameter. The density theorem
`AdelicGroupPoints.denseRange_finiteAdeles_algebraMap` puts every
transvection with a finite adelic parameter in the closure. A parameter
supported at $v$ inserts a local transvection at $v$ and the identity
elsewhere. By `GroupScheme.SpecialLinear.Root.eq_top_of_transvections`,
the inverse image of the closed subgroup in each local special linear
group is the whole group.

Multiply the insertions of local determinant-one points in the given open
sets. This product belongs to the closure. The splitting
`FiniteAdelicGL.splitAtPlaces` gives an open neighbourhood of the product
by imposing the local open conditions and the open integral subgroup away
from $S$. It therefore contains a rational special linear matrix.
