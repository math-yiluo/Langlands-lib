# A frame for the even special orthogonal Lie algebra

`Langlands.Endoscopy.EvenOrthogonal.EvenPowerFrameStatement` is a derived
local calculation for the regular orbit argument in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It uses the trace pairing and the extra Pfaffian
coordinate in size $2m+2$.

Take a complete nontrivially normed ultrametric field $F$ of characteristic
zero, $m\ge0$ and $d\in F^\times$. Use the Gram matrix $B$ of
$H^m\perp\langle 2,-2d\rangle$, the Lie algebra $Y$ of matrices skew for
$B$ with the entrywise supremum norm, and the conjugation action of the
determinant-one isometries. The index set $J$ consists of an extra index
$*$ and the integers $0\le i<m$. The bijection `evenPairs` pairs the two
copies of each index, with the left copy first. The map $\chi$ given by
`evenInvariant` and the degrees $k$ given by `evenDegree` are
$$
\chi_*(x)=\operatorname{pfaffianSum}(\text{evenPairs},Bx),\quad k_*=m,
\qquad \chi_i(x)=\operatorname{tr}(x^{2i+2}),\quad k_i=2i+1.
$$
The invariant map is continuous and constant on conjugacy classes. Scaling
two points of the same fiber by the same nonzero scalar preserves equality
of their invariants. The degrees satisfy $\sum_j 2k_j=2m(m+1)$.

There is a continuous family of linear maps $C_x:F^J\to Y$ with values
commuting with $x$, equivariant under conjugation, with
$C_{ux}(b)=C_x((u^{k_j}b_j)_j)$ for $u\ne0$. At every $x$ the map $\chi$
has strict derivative $q$ given by
$$
q(y)_j=a_j\operatorname{tr}(C_x(e_j)y),\qquad a_*=1,\quad a_i=2i+2,
$$
where $e_j$ is the coordinate vector. For nilpotent $x$ with $x^{2m}\ne0$,
$C_x$ is injective, and for all $w$ in a neighborhood of $x$ its counterpart
$C_w$ has range equal to the Lie centralizer of $w$. At $x$, $q$ is onto
and its kernel is the image of $z\mapsto xz-zx$ on $Y$.
