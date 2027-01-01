# Lifting the action of a positive parameter

`descentBased` proves `DescentBasedStatement`, the torus and transport
part of the construction at the beginning of Mœglin–Waldspurger, vol. 2,
VII.5.2, p. 814. We use the positive parameters of VII.1.1, pp. 749–750,
in the geometric chart of `MWParameters`. The torus point $q$ representing
$\mu$ need not come from a rational representative in the twisted space.

Positivity gives a based lift at each Galois element. Choose one lift for
each triple $(\omega(\sigma),\sigma q,z_\sigma)$, where $z$ is the central
translation of the inner form. The Borel condition is unchanged on such a
fibre. To use the condition at $\tau$ for a test element $g$ at $\sigma$,
apply it to $\tau^{-1}\sigma g$. This element still belongs to the connected
centralizer by `MW.Neutral.galois` and $\tau q=\sigma q$. The ambient Borel
is Galois invariant. Each coordinate of the triple is locally constant,
so the chosen lift is locally constant. For any lift, `MW.Neutral.galois`
and `MW.Neutral.conjugation` give the equivalence of connected membership
before and after $g\mapsto n_\sigma\sigma(g)n_\sigma^{-1}$.

Write $a\cdot q=aq\theta(a)^{-1}$ for twisted transport. For any family
of lifts, the Weyl cocycle identity and `MW.Frame.diff_mem_torus` put
$d=n_\sigma\sigma(n_\tau)n_{\sigma\tau}^{-1}$ in the ambient torus. The
product lift carries $\sigma\tau(q)$ to $z_\sigma\sigma(z_\tau)q$, while
$n_{\sigma\tau}$ carries it to $z_{\sigma\tau}q$. Comparing gives

$$
d\cdot q=z_\sigma\sigma(z_\tau)z_{\sigma\tau}^{-1}q=c\cdot q,
\qquad c=u_\sigma\sigma(u_\tau)u_{\sigma\tau}^{-1},
$$

where the second equality uses the inner-form identity `defect_eq`.
Since $c$ is central and toral, $dc^{-1}$ fixes $q$ by twisted transport.
`MW.Association.torus_stable` puts it in Labesse's stable centralizer.

On the ambient torus the action is independent of the lift, since two
lifts differ by an element of the same commutative torus. Comparing the
product lift with the chosen lift of the product gives the action law.
The inverse is the map for the inverse Galois element. Local constancy
of each orbit follows from local constancy of the chosen lifts and of
the original action on each geometric point.
