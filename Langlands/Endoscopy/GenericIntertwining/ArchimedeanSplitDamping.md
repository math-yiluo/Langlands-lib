# Continuing along a family of split sections

Use the pinned chart in AGIKMS v3, §2.7, Proposition 2.7.3 and the
archimedean reduction of §2.6, pp. 52–53. The following construction
specifies the variation of the target Jacquet integral in the split
calculation. It uses ordinary Euclidean length over both fields.

Write $R(g)$ for the squared length of the bottom row of $g$ and let
$H(g)=\log R(g)$ (`Split.rowHeight`). Since $\det g=1$, the bottom row
is nonzero. Thus $H$ is continuous, and on the chart $q(x)$ it equals
$\log(1+\|x\|^2)$. `Split.deform` sends $f$ to
$$
 f_z(g)=e^{-zH(g)}f(g).
$$
This gives $f$ at zero and fixes its values on all matrices with unit
bottom row length. Under left multiplication by the upper triangular
matrix with diagonal $(u,u^{-1})$, the height changes by
$-2\log\|u\|$. Therefore `UpperLaw.deform` shifts the inducing parameter
from $s$ to $s+2z/m$ for local absolute value $\|u\|^m$ and $m\ne0$.
`UpperNorm.deform` changes the total real exponent from $a$ to
$a+2\Re z$.

Let $d$ be the real dimension of the field. For a continuous section
with this norm law the Jacquet integral converges absolutely when
$a+2\Re z>d$. Suppose $a>d-1$ and the chart restriction of $D_t f$
is integrable for some $t$ with $\psi(t)\ne1$, where $D_t$ subtracts
right translation by $n(t)$. `UpperNorm.continuation` constructs a
`Split.Continuation` using
$$
 J(z)=\frac{1}{1-\psi(t)}\int
   (f_z(q(x))-f_z(q(x+t)))\,\psi(-x)\,dx.
$$
The `DifferenceBounds` estimates apply by `UpperNorm.moment` and the
assumption on $D_t f$. They give analyticity for $\Re z>0$ and continuity
from this half-plane at zero. Near $z=1$ both integrals converge
separately. Translation in the second integral gives the factor $\psi(t)$,
so $J$ agrees there with the ordinary Jacquet integral of $f_z$.
