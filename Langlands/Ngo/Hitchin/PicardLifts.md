# Representing lifts of points of the Picard scheme

The change of frame in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.5.6 and Proposition 4.5.7, pp. 62–63, motivates a relative
representability problem. If the unframed functor is represented by $P$,
one can first describe framed classes over $P$. This module gives the
general sheaf argument for that step.

Let $\pi:F\to h_P$ be a map of presheaves on schemes over $S$. The
presheaf `PicardLifts.lifts` on schemes over $P$ assigns to $V\to P$
the elements of $F(V)$ over this particular map. It is an fppf sheaf
if $F$ is one. Indeed, the underlying elements glue in the restriction
of $F$ to $P$, and separatedness of the restriction of $h_P$ gives
the required equality with the structural map.

`PicardLifts.representation` takes a representative $X\to P$ of the lifts
to a representation of $F$ by $X\to P\to S$. The map on points pulls
back the underlying universal element. Two maps with equal values have
the same composite to $P$ and agree by injectivity over that point.
Conversely any element $y$ of $F(T)$ defines the structure map
$\pi(y):T\to P$ over which $y$ has a representative.

`PicardLifts.smooth_representation` assumes that $P$ is smooth over $S$,
$F$ is an fppf sheaf, and $\pi$ is fppf locally surjective. Assume also
that over every $U\to P$ admitting a lift, the restriction of the lift
presheaf has a smooth affine surjective model over $U$. The sieve of
maps admitting lifts covers $P$ by local surjectivity at the identity.
The [descent of local models](../../GroupScheme/TorsorClassifyingStack/Models.md)
gives a representative over $P$, and `DescentModel.property` descends
smoothness along the same sieve. Composing with $P\to S$ gives a smooth
representative over $S$.
