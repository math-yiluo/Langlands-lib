# Extending a projected convolution in the infinite variable

This is an auxiliary argument for the infinite slices of the projected tests used in the comparison of Arthur, *A stable trace formula I*, §3, pp. 38–39, and §6, pp. 88–89, (6.6).

Let $Z\le X\le Y$ be closed subgroup inclusions. Let $h\in C_c(X,\mathbb C)$ and $k\in C_c(Y,\mathbb C)$, with a circle character $\chi$ of $Z$. For $x\in X$ and any $a\in Y$, `integrand` is

$$
g_a(z,y)=h(y)\chi(z) k(y^{-1}zax),\qquad (z,y)\in Z\times X.
$$

For $a$ in a compact set $U$, `compact` bounds the support uniformly. The variable $y$ lies in the closed support of $h$ and $z$ lies in the intersection of $Z$ with
$(\operatorname{tsupp} h)(\operatorname{tsupp} k)\{x^{-1}\}U^{-1}$ in $Y$.
Closedness of both embeddings gives compactness.

For continuous $\chi$ and the measure and countability hypotheses of `on_subgroup`, the integral against $dz\,dy$ at $a\in X$ equals the projection with character $\chi$ of $h*(k|_X)$ at $ax$. The compact bound and continuity give integrability. Fubini and associativity then give the identity.

`smooth` is a separate criterion for a family $g_a(t)$ indexed by the infinite adelic points of a smooth group. Suppose it factors as $w(t)\phi(j(t)a)$ with $w,j$ continuous and $\phi$ plot-smooth, and the family vanishes outside a common compact set of parameters $t$ over each compact set of $a$. Its integral is plot-smooth. Around a given $a$ choose a compact neighbourhood and multiply $w$ by a compactly supported continuous cutoff equal to one on the associated compact parameter set. The integral is unchanged there. The smooth translated integral theorem in `NormOneSquareProof` applies to the modified weight, and smoothness is local. This leaves the factorization to be checked for the chosen kernels.
