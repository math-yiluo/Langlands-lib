# A projector for a maximal parabolic

`ParabolicProjectorStatement` is an internal estimate for matrix cutoffs in
Waldspurger's Lie algebra trace formula (1995, V.2–5). Its ingredients are
the omitted-root gap of `MatrixRepresentation.exists_maximalParabolic_orbitPairing_gap`
and the orbit coordinates of `OrbitMatricesStatement`.

Let $G$ be a connected reductive group over a nonarchimedean local field
$F$, let $i:T\to G$ be a maximal split torus, and fix simple relative roots
by a generic cocharacter. Choose a simple root $\alpha$ and a compact subgroup
$K$ of $G(F)$. There is an algebraic matrix representation $\rho$ in which the
standard maximal parabolic omitting $\alpha$ is exactly the stabilizer of a
coordinate line $F e_j$. Write $r(g)=\rho(g)_{jj}$ on rational points. There
are a standard cocharacter $\zeta$ for this parabolic and a rational character
$\chi$ of $T$ with $r(i(a))=\chi(a)$.

There is a continuous matrix representation $\sigma$ of $G(F)$ in positive
dimension with $\sigma(g)=V\rho(g)U$, where $VU=1$ and the image of $U$ is
the span of the $\rho(g)e_j$. Both $\sigma(k)$ and its inverse have entries
of norm at most one for $k\in K$. A nonzero idempotent $P$ satisfies

$$
 \sigma(p)P=r(p)P,\qquad P\sigma(\bar p)=r(\bar p)P
$$

for rational points in the parabolics of $i\circ\zeta$ and its opposite,
respectively. The function $r$ is one on both corresponding unipotent groups.

There are constants $C,\delta>0$ such that whenever
$\operatorname{ord}_F\beta(a)\ge 0$ for every simple root $\beta$, the
maximum entry norm for the residue-normalized absolute value satisfies

$$
 \|\sigma(t)-r(t)P\|_{\max}\le C\,|r(t)|
 \exp(-\delta\operatorname{ord}_F\alpha(a)),\qquad t=i(a^{-1}).
$$

The inverse here converts the chamber of nonnegative orders to the direction
in which the distinguished coordinate dominates. The decay uses only the
omitted root, even when another simple root has order zero.
