# Comparing embeddings through fixed points

Let $K/F$ and $L/l$ be the maximal unramified extensions, with the given
compatible embeddings into $L$. Write $a,b$ for the two unramified building
maps, $j$ for the local descent embedding and $S$ for a chart action over
$L/F$ along coefficient conjugation. The lemmas here reduce the desired
identity $I\circ a=b\circ j$ to rigidity of maps on apartments.

## Restricting the action

For an intermediate field $E$ normal over $F$, conjugating an automorphism
fixing $E$ by an $F$-automorphism again fixes $E$. Hence the common fixed set
of the action over $L/E$ is stable under $S$ (`stable`). Let $J$ be an
equivariant injection with this image and affine on translated apartments.
For $\sigma\in\operatorname{Aut}_F(L)$, take a building permutation $R$
realizing the action of its restriction to $E$, also affine on charts.
The maps $S_\sigma\circ J$ and $J\circ R$ are equivariant along the same
point map by compatibility of scalar extension with conjugation. Stability
puts the image of the first in that of the second. `intertwines` applies
`LiftComparison.unique` to give equality.

## The two towers

For $E=K$ take $J=I$ and $R$ from the unramified lift over $F$. Each $a(y)$
is fixed by $R$, so $I(a(y))$ is fixed by every $S_\sigma$ (`lower_fixed`).
`lower_smul` identifies the action on this composite using the tower law.

For $E=l$ take $J=b$. The restriction of $S$ over $l$ is the unramified
coefficient action by `act_tower`, so `lift_range` gives the required fixed
set. With the given local action $\rho$, `upper_properties` now gives
$$S_\sigma(b(z))=b(\rho_{\sigma|_l}(z)).$$

`UniqueDescent` expresses uniqueness of an equivariant map affine on charts
with image in the full fixed set, relative to a specified map. In
`upper_compare`, any such map has values $b(z)$ by the fixed set description
over $l$. Lift each automorphism of $l/F$ by `lift_aut`. The displayed formula
and injectivity of $b$ show $z$ is fixed by $\rho$, hence lies in the image
of $j$. Apply `unique` once more, now comparing with $b\circ j$. This proves
`UniqueDescent` for that composite.
