# Filtration quotients for even special orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.EvenGradedCompactStatement` is a geometric
lemma for the orbital integrals relevant to [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It supplies compactness for the weight filtration
in the rational coordinates used by `Generic.evenPoints`.

Take a prime $p$, a `PadicField` $K$ in universe zero with topological data
$T$, and write $F$ for its carrier. For $m\ge0$ and $d\in F^\times$, use the
Gram matrix of $m$ hyperbolic planes and $\langle 2,-2d\rangle$. Suppose
$W$ is an independent, spanning integer grading of this coordinate space,
and $W_i$ is orthogonal to $W_j$ when $i+j\ne0$.

Then the determinant-one isometries preserving each subspace
$\sum_{i\ge a} W_i$ by inclusion form a subgroup $P$ with compact left
quotient $P\backslash G$. This includes both square and nonsquare $d$.
