# Identifying the continued split Jacquet value

This module connects two ways of evaluating the target Jacquet functional
in the split calculation of AGIKMS v3, §2.7, Proposition 2.7.3. The analytic
argument addresses the archimedean reduction in §2.6, pp. 52–53.

For a section $g$ with chart $q(x)=\widetilde w^{-1}n(x)$, `Continuation`
specifies a scalar function $J(z)$ holomorphic for $\Re z>0$ and continuous
at zero from that region. It must agree near some point in this half-plane
with the absolutely convergent integral

$$
 \int e^{-z H(x)}g(q(x))\psi(-x)\,dx.
$$

`Continuation.translate` assumes the chart of $g$ is measurable, $H$ is
nonnegative and measurable, the chart of $D_t g$ is integrable, and
$|H(x)-H(x+t)|\,|g(q(x+t))|$ is integrable. Here $D_t g$ subtracts the
right translate by $n(t)$. The result is

$$
 (1-\psi(t))J(0)=\Omega(D_t g).
$$

The first coefficient in `DifferenceBounds` is $g(q(x))\psi(-x)$ and the
second is $g(q(x+t))\psi(-x)$. The two heights are $H(x)$ and $H(x+t)$.
On the germ of convergence the second integral equals $\psi(t)$ times
the first by additive translation invariance. The boundary theorem
identifies the difference at zero, using the chart translation identity.

`Comparison.continued` takes $g$ to be the pinned intertwining integral
of $f$. The convergence of the chart of $D_tg$ and the translated
comparison come from `Split.Comparison`. When $\psi(t)\ne1$ this yields
$\gamma J(0)=\Omega(f)$. The continuation, measurability and the weighted
moment remain hypotheses of this implication.
