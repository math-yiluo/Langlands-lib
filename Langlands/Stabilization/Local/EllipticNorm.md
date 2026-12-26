# A fixed lift of a power of the Galois norm

`EllipticFiniteness.norm_lift` supplies the norm hypothesis of
`finite_fibre` for the twisted torus complex of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.5,
pp. 1234–1236. The argument derives a lift from ellipticity on the
coroot lattice.

Let the twist $\theta$ commute with the action $\sigma$ of the finite
group $\Gamma$, assume `Elliptic D θ σ`, and let $m\geq 0$ satisfy
$\theta^m=1$. For each coroot, sum its transforms by
$\theta^j\sigma(g)$ for $0\leq j<m$ and $g\in\Gamma$, using the
coweight maps in `traceRoot`. This sum belongs to the coroot span.
Reindexing by multiplication in $\Gamma$ and shifting $j$ through a
period make it fixed by both actions. Ellipticity forces it to be zero.

Lift $b\in\widehat T/Z(\widehat M)$ to $t\in\widehat T$ and put
$s=\prod_g g(t)$. Then $s$ is $\Gamma$-fixed. Evaluating $t$ on the
zero sums just found shows that $\prod_{j<m}\widehat\theta^j(s)$ is
trivial on all coroots and hence central.

The recursion $u_0=1$, $u_{j+1}=u_j\widehat\theta^j(s)$ produces
$\Gamma$-fixed elements with

$$
 \frac{u_j}{\widehat\theta(u_j)}
    =\frac{s}{\widehat\theta^j(s)}.
$$

Take the image of $\prod_{j<m}u_j$ in
$\widehat T/\widehat T^{\widehat\theta,0}$. It is fixed, and applying
the differential gives $N_\Gamma(b)^m$ because the product of the
denominators disappears modulo the centre.
