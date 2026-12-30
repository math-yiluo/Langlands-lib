# Real unipotent orbital estimates

Arthur, *The local behaviour of weighted orbital integrals*, pp. 245–247,
uses exponential coordinates and a compact average to describe unipotent
orbital measures. `RealUnipotentEstimateStatement` derives a bound for
one real unipotent orbit with the normalization needed in descent.

Let $J$ be a connected reductive group over $\mathbb R$ with a closed
immersion $j$ into an affine group $G$. Take $z\in J(\mathbb R)$ such that
$j(z)$ is unipotent in every algebraic matrix representation of $G$.
Let $H$ be the real points of the algebraic identity component of the
centralizer of $z$ in $J$. Use a two-sided Haar measure on $J(\mathbb R)$
and a compatible quotient measure $d\dot x$ on $H\backslash J(\mathbb R)$
for the chosen subgroup Haar measure. Its image $\rho$ by
$Hx\mapsto x^{-1}zx$ is finite on compact sets.

For a continuous unitary character $\omega$ of $J(\mathbb R)$ trivial
on $H$, put $d(Hx)=\omega(x)f(x^{-1}zx)$. For $\omega$ nontrivial on
$H$, put $d=0$. If $f$ is continuous, supported in a compact set $L$
and bounded in modulus by $b$, then $d$ is integrable and
$$
\int |d(\dot x)|\,d\dot x \le \rho(L)b.
$$
This is the ordinary conjugacy estimate in the subgroup. It contains
neither the Arthur weight nor an ambient discriminant.
