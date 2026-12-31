# Occurrence of ambient components in a Levi embedding

Let $m:M\to G$ be a Levi embedding of multiple groups over a field $k$
of characteristic zero, with $G$ satisfying the K-condition. Write $a$
for the map on indices. Fix $x\in M_i(k)$ with strongly regular image
$m_i(x)$ in $G_{a(i)}$. Suppose $y\in G_j(k)$ is geometrically conjugate
to this image in the sense of the frame class of $G$. Then
$$
 j\in \operatorname{im}(a).
$$

`LeviIndexCoverageStatement` assumes `FrameInnerChangeStatement` and
`LeviRegularConjugacyStatement`. It gives the existence of a Levi
component over $j$. Finding a rational point there with the prescribed
conjugacy properties is a separate lifting problem.

This criterion follows from the frame and Levi subgroup conditions of
Arthur, *A stable trace formula I. General expansions*, §4, pp. 51–53.
The key condition is that the Levi indices cover exactly those ambient
indices to which the Levi transports as a rational Levi by some frame
in the class.
