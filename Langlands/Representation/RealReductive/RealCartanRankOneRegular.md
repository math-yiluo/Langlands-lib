# Regularity off the null cone at a rank-one wall

Let a real finite-dimensional Lie algebra have linear coordinates
$Z\times\mathbb R^3$ sending $(z,u,v,y)$ to $j(z)+uE+vF+yH$, with $j$ central
and $(H,E,F)$ an $\mathfrak{sl}_2$ triple. Write $q=uv+y^2$.
`rankOneWallAdMatrix` is the adjoint matrix on the triple in the order $E,F,H$,
$$
\begin{pmatrix}2y&0&-2u\\0&-2y&2v\\-v&u&0\end{pmatrix}.
$$
`charpoly_ad_of_central_sl2` conjugates the adjoint operator to the product
of zero on $Z$ and this matrix by expanding the brackets. Taking the determinant
of the characteristic matrix gives $X^{\dim Z+1}(X^2-4q)$.

`isRegular_of_central_sl2` deduces regularity when $q\ne0$. Indeed the trailing
degree is then $\dim Z+1$, a lower bound for the trailing degree at every point.
Comparing with a regular element, which exists over the infinite field of real
numbers, identifies this minimum with the Lie rank.

At a rank-one Cartan wall the exponential chart Lie equivalence carries the
central root kernel and split triple of `RealCartanRankOneCoordinates` into
the fixed tangent algebra. `isRegular_rankOneExponentialSliceCoordinates`
applies the preceding calculation there. For a Harish-Chandra class group with
the splitting of the adjoint difference at the wall,
`eventually_regular_rankOneExponentialSlice` applies the local regularity
equivalence of `HarishChandraExponentialSliceRegularity`. Thus near zero the
translated exponential is regular whenever $q\ne0$.
