# From generic compositions to wall identities

`ChamberWallReductionStatement` asserts that `StandardIntertwiningStatement` on finite coordinate spaces, `StandardCompositionStatement` and `StandardReturnStatement` imply `ChamberWallStatement`. This is an internal reduction of the wall condition for the half-shift family of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §2.7, p. 39. It separates composition of the standard operators from the effect of twisting along a wall.

Use a rational chamber system over a nonarchimedean local field of characteristic zero, a tempered inducing representation, full lattice coordinates and `HasStandardPairs` on a regular set $S$. Write $J_P,J'_P$ for the operators from the base to $P$ and back, evaluated with auxiliary variable zero. For an adjacent pair, order the two chambers $P,Q$ so the path from the base through $P$ to $Q$ is distance additive. The standard intertwining hypothesis supplies rational continuations $A,A'$ of the integrals between these chambers. There is a dense open set $U$ of the unitary torus where both of these fractions are regular. On $S\cap U$ the composition hypothesis gives the identities

$$
 J_Q(s)=c A(s) J_P(s),\qquad
 J'_Q(s)=d J'_P(s) A'(s)
$$

with constant factors allowing changes of Haar normalization. By the return hypothesis, for each $s\in S\cap U$ there is a base endomorphism $Z_s$ satisfying

$$
 A'(s)A(s) J_P(t)=J_P(t)Z_s
$$

for every $t\in S\cap U$. This permits different actions on different summands of a reducible inducing representation. In particular, the composite $J'_Q(s)J_Q(s)$ equals $J'_P(s)J_P(s)$ multiplied on the right by $cd Z_s$.

The conclusion holds for every $s\in S$, even when $s\notin U$. For sufficiently small auxiliary shifts on the wall, the two forward operators differ by one fixed left isomorphism and the two products with their opposite operators by one fixed right unit. The neighborhood works for all the walls at this $s$. The reduction is conditional on the three standard operator statements.
