# Exponential charts on isometry groups

`Langlands.Endoscopy.Tempered.IsometryExponentialStatement` is a local analytic
lemma for nilpotent orbits in the setting of AGIKMS, Appendix D.4, pp. 188–189
([v3](https://arxiv.org/abs/2410.13504v3)). It isolates the exponential chart
needed to study conjugation in matrix groups preserving a form. The lemma is
derived here, with the algebra and adjoint operation left general.

Let $F$ be a nontrivially normed ultrametric field of characteristic zero and
$A$ a complete normed $F$-algebra, both in universe zero. Fix a unit $Q$ and a
continuous $F$-linear map $\sigma$ on $A$ which fixes $1$ and reverses products.
Suppose the subspace $L$ is given by $\sigma(z)Q+Qz=0$, and the subgroup
$G\subset A^\times$ is given near $1$ by $\sigma(g)Qg=Q$. Then on an open
neighborhood of $0$ in $L$, exponentiation defines a homeomorphism onto an
open neighborhood of $1$ in $G$, taking $0$ to $1$.

The local hypothesis on $G$ permits additional group conditions which hold
automatically for isometries sufficiently close to the identity. The given
map $\sigma$ need not be involutive.
