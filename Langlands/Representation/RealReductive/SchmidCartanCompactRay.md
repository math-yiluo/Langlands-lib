# The split character formula from the compact ray

This module combines the real rates on a split tube with the rank-one
matching argument in [SchmidCartanRayCharacter](SchmidCartanRayCharacter.md).
Write $H$ for the coroot, $T=E-F$ for the compact direction, $z$ for the
common kernel variable, and $a_w(z),r_w$ for the wall weights and real
normal rates. Let $A$ and $B$ be the chamber denominators along $H$ and
$T$ respectively, with their own half sums. A prime here denotes the
normal derivative at $(0,0)$.

`compactRayNumerator` is the sum
$$
\sum_{w\in S} c_w\exp(a_w(z)+i r_w t).
$$
The selected Weyl subset $S$ and coefficients $c_w$ are inputs. Suppose
this sum equals $B(z,t)\theta(b\exp(z+tT))$ near zero on the positive ray.
Suppose also that the chosen positive roots select exactly those indices
in $S$ with negative normal rate. With $s$ the wall reflection,
`eventually_splitWall_eq_of_compactRay` gives
$$
 A(z,t)\theta(b\exp(z+tH)) = \frac{i A'}{B'}
 \sum_{w\in S} c_w
 \begin{cases}
 \exp(a_w(z)+r_w t) & r_w<0,\\
 -\exp(a_{ws}(z)+r_{ws} t) & r_w>0.
 \end{cases}
$$
This holds for all $t>0$ and all $z$ in a neighborhood of zero.

The theorem assumes a compact rank-one wall point in a theta-stable Cartan,
`IsConnectedRealPoints`, equality with the zero group, and a free Weyl
orbit of a parameter real on normalized coroots. It requires the regular
central germ equations, a smooth regular class representative for a
Casimir eigendistribution with the indicated tangent splitting, and the
polynomial bound for the discriminant-weighted character.

[SchmidCartanWallExpansion](SchmidCartanWallExpansion.md) supplies a common
split exponential sum near the wall and at infinity. Extending the compact
coefficients by zero and multiplying the scaled ray sum by $i$ gives the
assumed compact numerator. The two denominator square formulas and simple
split zero come from [CartanChamberDenominatorSquare](CartanChamberDenominatorSquare.md)
and [CartanChamberWallZero](CartanChamberWallZero.md). The reflection
identities in [RealCartanWallOrbit](RealCartanWallOrbit.md) supply the two
indices per wall weight. Applying the ray matching theorem determines the
common split sum, which is then substituted into the tube expansion.
