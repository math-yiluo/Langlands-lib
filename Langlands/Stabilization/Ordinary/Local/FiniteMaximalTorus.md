# A rational maximal torus with prescribed conjugacy class at a finite place

Let $F$ be a number field, $v$ a finite place, $G$ a connected reductive
$F$-group and $j:T\to G_{F_v}$ a maximal torus.
`FiniteMaximalTorusStatement` asserts that there are a maximal torus
$i:S\to G$ over $F$, an isomorphism $a:S_{F_v}\to T$ over $F_v$ and a point
$g\in G(F_v)$ such that
$$
\operatorname{Int}(g)\circ i_{F_v}=j\circ a.
$$
Thus the statement prescribes rational conjugacy over the completion,
including an equality of embeddings.

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2, p. 99, uses
this assertion for the quasisplit Levi group and the transferred maximal
torus. The formulation here works for any connected reductive group. The
Lie algebra argument underlying `simultaneousRealMaximalTorusApproximation`
also applies at a finite place. In Lie algebra coordinates, an open set of
vectors has connected centralizer conjugate to $T$. Density of $F$ in
$F_v$ allows a rational vector to be chosen there. This yields the desired
conjugacy without a claim about density of the group of rational points.
