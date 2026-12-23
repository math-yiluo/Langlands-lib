# Infinitesimal inversion on regular rays

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.2, p. 124, use the Taylor series of smooth extensions of orbital functions on each chamber. In I.5.9, p. 139, the proof of (3) uses regular inversion to pass from zero infinitesimal expansions on the stable side to zero expansions on the source side. This module proves the analytic step on a ray in a chamber.

For a function $f$ smooth at zero, `coeff f n` is $f^{(n)}(0)/n!$. If the earlier coefficients vanish, Taylor's theorem on a ball gives
$$
 f(t)-t^n\operatorname{coeff}(f,n)=o(t^n)\quad(t\downarrow 0).
$$
Hence all the coefficients vanish exactly when $f(t)=o(t^n)$ on the positive side for every $n$. For the converse, induct on $n$ and subtract the remainder. If the remaining monomial had nonzero coefficient, the little-o inequality with half the norm of that coefficient would fail at every positive $t$.

Suppose on a small positive interval that $f(t)=\sum_j a_j(t)g_j(t)$ with finitely many terms and bounded $a_j$. Then `recover` deduces vanishing of the Taylor series of $f$ from vanishing for every $g_j$, given smoothness of $f$ and the $g_j$ at zero. No derivative of an $a_j$ occurs in the proof. `recover_block` obtains this conclusion from forward matching by the finite matrices of `SimultaneousTransfer.FiniteBlock` using their left inverse, as in I.4.9 (4)–(5), pp. 91–92. `bounded` verifies the bound for a constant component index, fixed absolute row normalization and transfer factors of absolute value one. These results assume the regular matching data along the ray and do not construct them for a group.
