# The determinant of the power map in right translation coordinates

Let $x\in GL_r(F)$ over a field $F$, and suppose $x^n$ is regular semisimple. Write $D$ for `BaseChange.weylDiscriminant` and

$$
L=\sum_{i=0}^{n-1}\operatorname{Ad}(x)^i.
$$

This is `kpPowerLinearTerm`, the linear term in the formal expansion of $((1+Y)x)^n x^{-n}$ at $Y=0$. `KPRegularPowerJacobianStatement` gives the algebraic determinant identity

$$
\det(L)D(x)=n^r D(x^n).
$$

`isUnit_det_kpPowerLinearTerm` deduces that the determinant is invertible when $n$ is nonzero in $F$.

## Proof

Set $d=\operatorname{Ad}(x)-1$ and $b=\operatorname{Ad}(x^n)-1$. `kpLinearAdjoint_pow` and the geometric sum identity give $Ld=dL=b$. The regularity of $x^n$ implies that of $x$. Both kernels have dimension $r$ by `finrank_ker_adjointDefect`, so the inclusion of the kernel of $d$ in the kernel of $b$ is equality. The image of $b$ lies in that of $d$, and $L$ acts by $n$ on the common kernel.

For each operator let $P_d$ or $P_b$ be the projection to its kernel along its image. `det_defect_ratio` computes $L(P_d-d)$ on the direct sum of the kernel and image of $b$. It is the composite of the map scaling the kernel by $n$ and fixing the image, followed by $P_b-b$. The scaling map has determinant $n^r$. `det_ordinaryWeylDifferential` identifies the other two determinants with $D(x)$ and $D(x^n)$, proving the formula.
