# Lifting fixed points from components

The duality argument in Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §6.6, pp. 382–383, uses local components to test the lifting conditions
on global fixed points. This statement isolates the passage from components to
points for the quotient of dual centres in §6.5.

For a map $i:I\to G$ of connected reductive groups over a number field, let
$M=\pi_1(I)$ and $R=\ker(M\to\pi_1(G))$. Restrict the Galois action along any
homomorphism $d:\Delta\to\Gamma_F$. Write $D(A)=\operatorname{Hom}(A,\mathbb C^\times)$.
The map `localRestriction` regards a globally fixed point of $D(R)$ as fixed by
$\Delta$. The map `localProjection` restricts a $\Delta$-fixed character of $M$
to $R$.

`ComponentLiftStatement` says that a point of $D(R)^\Delta$ has a lift in
$D(M)^\Delta$ if and only if its connected component contains the projection
of some point in $D(M)^\Delta$. In particular every point in the identity
component lifts. This formulation also covers actions with a kernel and
character modules with torsion.
