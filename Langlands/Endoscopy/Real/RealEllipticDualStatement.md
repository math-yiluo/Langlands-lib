# Dual Weil cohomology for twisted elliptic tori

This module uses the complex of tori for $1-\theta$ with trivial rigidifying subgroup, as in Kaletha, arXiv:2210.02519v2, §5.1, pp. 38–39, and the opposite-component identity in Kaletha–Mezo, arXiv:2605.06922v1, Proposition 5.1.1. This is the compact torus calculation for AGIKMS, arXiv:2410.13504v3, Appendix E.1. The result concerns the group of dual classes. It does not assert the arithmetic duality theorem.

## The quotient and the statement

Write $S=(\mathbb C^\times)^{m+1}$ with $W_{\mathbb R}$ acting by inversion off $\mathbb C^\times$. The dual differential $D$ is trivial on the first $m$ coordinates and squaring on the last. A cycle $(c,s)$ consists of a continuous map $c:W_{\mathbb R}\to S$ and $s\in S$ with
$$
 c(wv)=c(w)\,w(c(v)),\qquad D(c(w))s=w(s).
$$
The quotient `EllipticWeil.H1` divides by the image of $g\mapsto (w\mapsto w(g)/g,D(g))$. The fixed points of $S$ are precisely the signs, a finite group with trivial identity component. Thus reduction by the image of that component leaves this quotient unchanged.

`RealEllipticDualStatement` asserts that the homomorphism `normalClass` from $\{\pm1\}^{m+1}\times\mathbb Z^m$ to this quotient is bijective. On input $(s,n)$ it uses the given signs for the second entry and sends $j$ to one in the cocycle. On the complex subgroup the cocycle has entries $(z/\bar z)^{n_i}$ in the fixed coordinates and one in the inverted coordinate. Its value at $zj$ is its value at $z$.

## Results proved here

Projection to the last coordinate gives a binary cycle and hence trivial restriction of this coordinate to the complex subgroup. In any coordinate the relation $j^2=-1$ forces the restricted character to be trivial at $-1$, and conjugation by $j$ sends it to its inverse. The lemma `even_angular_weight` gives the indicated integer power. Multiplying by the boundary of a coordinatewise square root of $c(j)$ sets the value at $j$ to one. The remaining point is then a sign vector. Two normalized cycles in the same class coincide, since their change of representative must be fixed by inversion and hence has trivial boundary.

The module constructs the homomorphism using the cocycle law of the section of weight one and integer powers. It verifies the binary sign of a normal cycle. For a nonnegative weight with last entry zero the first coordinate of the cycle agrees with the torus part of `ellipticSection`. Inverting the frequency gives the inverse cocycle and leaves the signs unchanged, as required when using the inverse parameter in the opposite-component pairing.
