# Transporting an invariant fiber and a homogeneous frame

`Langlands.Endoscopy.Tempered.HomogeneousRayStatement` gives a scaling
criterion for the square dilations in `AdjointSlicesStatement`, motivated
by [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.

Let $G$ act on a normed space $Y$ over a nontrivially normed field $F$,
commuting with scalars. Let $J$ be finite. Suppose $\chi:Y\to F^J$ is
continuous and invariant, with multiplication by each nonzero scalar
carrying fibers into fibers. Assume a nonempty family $(X_a)$ lies in
one fiber and that its $G$-orbits cover that fiber. Let $C_w:F^J\to Y$
be continuous linear maps with $g\cdot C_w(b)=C_{g\cdot w}(b)$ and
$C_{uw}(b)=C_w((u^{k_j}b_j)_j)$ for $u\ne0$, where $k_j\ge0$ are integers.

Fix $s\in F^\times$ with $\lVert s\rVert<1$. If $s^2(g\cdot x)=x$ for
some $g$, then $\chi(x)=\chi(0)$. At each $n\ge0$ the points $s^{2n}X_a$
have a common invariant $b_n$ with $b_n\to\chi(0)$ and their orbits cover
the entire fiber of $b_n$. There are linear automorphisms $L_n$ of $F^J$
with
$$
g\cdot C_{s^{2n}(g^{-1}\cdot w)}(v)=C_w(L_n v),\qquad
\det L_n=(s^{\sum_j 2k_j})^n.
$$
For every zero neighborhood $V$ there is a zero neighborhood $W$ with
$L_n(W)\subseteq V$ for all sufficiently large $n$. This condition allows
degree zero coordinates.
