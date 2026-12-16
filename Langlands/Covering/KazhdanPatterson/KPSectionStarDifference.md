# A local test for the difference of the star orbital integrals

Let $f$ and $\tilde f$ be Schwartz–Bruhat functions on the ordinary group and its cover. Write $s$ for the corrected star map and $d$ for the Weyl discriminant factor. For each $x$ with $x^n$ regular semisimple, `exists_kpSectionStarDifference` gives a single ordinary Schwartz–Bruhat function $g$ such that for all $y$ in a neighborhood of $x$,

$$
O_y(g)= d(y^n)\,\widetilde O_{y,s(y)}(\tilde f) - d(y)\,O_y(f).
$$

The same quotient measure is used in all three integrals. The formula holds for every measure finite on compact sets. This local construction adapts the regular star pullback to the difference in the spherical orbital identity. It allows the use of ordinary orbital nonvanishing results, without restrictions on the tests away from the regular locus.

The proof chooses a clopen neighborhood of the characteristic coefficients of $x^n$ consisting of separable polynomials. Its inverse image $B$ is conjugation invariant. `kpSectionStarCutoff` is $\tilde f(s(z))$ when $z^n\in B$ and zero elsewhere. It is locally constant by continuity of the star at regular powers. The projection of the topological support of $\tilde f$ intersects $B$ in a compact set of regular semisimple elements, so `kpRegularPowerCompactness` gives compact support after pullback.

Take $g$ to be $d(x^n)$ times this cutoff minus $d(x) f$. Near $x$, both Weyl factors are constant and every conjugate of $y^n$ belongs to $B$. Conjugation equivariance of the corrected star then gives the covered integrand. The regular semisimple orbit homeomorphism ensures compact support and integrability of the two ordinary orbital integrands, justifying subtraction.
