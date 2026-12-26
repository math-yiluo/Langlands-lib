# Levi indices and signed coefficients of a deformed unit integral

The sum defining a deformed integral in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196, uses the
Levis above the starting Levi. Comparing with the restriction calculation
of II.1.7 (9)–(11), pp. 202–203, requires compatible indices and coefficients
for several starting Levis. The definitions here implement this comparison
in the Euclidean spaces of `UnitDeformation` and `LeviRootRow`.

## The interval

Write $A_R$ for the flat of $R$ in the common diagram and $V_R$ for its
relative space. `UnitDeformation.LeviEmbedding` specifies a linear isometry
$\varphi$ into the space of the integral. The roots of the upper row $H$
are the restrictions of the integral's roots along this isometry. The
initial flat is $\varphi A_L$, with $L\le H$. Joins of indices must give
intersections of flats.

`LeviRootRow.subinterval` first identifies the flats in the root row
contained in $A_L$. Indeed, $A_R\subseteq A_L$ gives
$A_{L\vee R}=A_L\cap A_R=A_R$, so injectivity gives $L\le R$.
Antitonicity proves the converse. `leviSpaces_mapSub` then transports
these flats to the integral. `LeviEmbedding.equiv` sends $R$ in the
closed interval `segment L H` to $\varphi A_R$. By `normal_eq` the normal
space in this summand is $\varphi(V_R\cap V_L^\perp)$.

## The root list

`LeviEmbedding.RootMap` records a map $q$ from the root indices of the
integral to a list $(x_j,\chi_j,c_j)$ in the common coordinates. The
marked vector $x_{q(i)}$ must be the projection to $A_L$ of the adjoint
image of the integral root $\alpha_i$. For each nonzero $x_j$, characters
agree along its fiber and $c_j$ is the sum of the integral's real factors
there. In particular an empty fiber requires $c_j=0$ when $x_j\ne 0$.

`RootMap.coefficient_eq` computes the signed coefficient at any torus
point by `onFlat` on $V_R\cap V_L^\perp$ with these data. The proof
uses `signedBasis` to pass to ordered tuples. Orthogonal projection
commutes with the embedding after restriction by its adjoint. Basis
cardinality, flat membership and Gram volumes are preserved by the
isometry, giving `onFlat_map`. Finally `onFlat_fibers` uses `groupMoment`
to sum the logarithmic weights along $q$. A tuple of nonzero volume is
independent, so a zero projected vector never requires a character or
scalar comparison. In rank zero the tuple is empty.

The embedding and the root data are hypotheses. The construction does
not identify the values of the underlying orbital integrals.
