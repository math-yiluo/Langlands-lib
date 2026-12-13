# Smooth separated tests for a real hyperbolic chart

This constructs real Schwartz tests adapted to the local fiber integral in `HermitianHyperbolicChart`. The aim is to realize the nonvanishing at level zero used in the dilation argument of Weil, *Sur la formule de Siegel dans la théorie des groupes classiques* (1965), p. 74.

For a finite-dimensional real normed algebra $A$, a `ChartTest` consists of four smooth compactly supported complex functions on $A$. Write these as $F,Y,W,K$. The closed support of $Y$ lies in the units, and $K(0)=1$. The separated factor is $F(x)W(w)Y(y)$ for $y$ invertible.

`exists_normalized_bump_along` starts from a smooth nonnegative bump equal to one at the image of a point. It pulls the bump back along a continuous map for which compact sets inside the chosen neighborhood have compact preimage. The integral against a measure positive on open sets and finite on compacts is strictly positive, so dividing by it normalizes the integral. `ChartTest.exists_normalized` applies this result to the identity, the inclusion of a real subspace, and the open embedding of the units. Thus one can prescribe iterated integral one for the separated factor, using additive Haar measures on the algebra and subspace and Haar measure on the units.

For an involution $\sigma$ and smooth $q:A\to A$, `onTriples` evaluates
$$
K(q(x)+\sigma(y)z+\sigma(z)y)F(x)W((\sigma(y)z-\sigma(z)y)/2)Y(y).
$$
It is smooth everywhere and vanishes at singular $y$. On its nonzero set, the four coordinates $x,y,i,w$ belong to the respective compact supports, taking the preimage of the unit support in $A^\times$. The continuous map using `hyperbolicLast` recovers the original triple from these coordinates by `hyperbolicLast_value_skew`. The image of the product of the four compact sets is therefore a compact set containing the closed support. `schwartz` packages the resulting smooth compactly supported function as a Schwartz map.
