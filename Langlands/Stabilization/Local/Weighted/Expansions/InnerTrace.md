# Dual integral on the untwisting fibre

`InnerTraceStatement` specializes Mœglin–Waldspurger, vol. 1, III.2.4,
printed p. 328, formula (1), to the scheme data of III.2.3, p. 325.
It constructs compatible quotient and dual measures with the two group
measures given.

Let $p$ be prime and $F$ a finite extension of $\mathbf Q_p$ with its
canonical topology, in Lean universe zero. Take an adjoint quotient
$m:G\to A$, a quasi-split $H$, a torus $D$, a closed subgroup $i:G\to H$
and an fppf quotient $q:H\to D$ by the image of $i$. Let $a\in A(F)$
and $d\in D(F)$. Suppose $j:G\to H$ is a scheme map giving the pullback
of $q$ over $d$, using $F$ over itself as terminal test scheme. Require
on every test scheme $T$ the covariance
$j(gx\theta_{a_T}(y))=i(g)j(x)i(y)$, where $\theta_{a_T}$ is the inner
action of the pullback of $a$. Suppose every $u\in D(F)$ is $q(z)d^n$
for some $z\in Z(H)(F)$ and $n\in\mathbf Z$.

Write $G,H,D$ for the rational point groups in the rest of this page.
`FibreTrace` includes the assertion that their affine point topologies
make them second countable, locally compact, Hausdorff, totally
disconnected topological groups, with $H$ nonarchimedean. Use Borel
structures on all three groups and on the Pontryagin dual $D^\vee$.
For arbitrary Haar measures $dg,dh$, the measure $dh$ is also right
invariant. There are Haar measures $dD,d\kappa$ on $D,D^\vee$ with

* $dh(K)=dg(i^{-1}(K))\,dD(q(K))$ for some compact open subgroup $K$ of $H$,
* $dD(U)\,d\kappa(U^\perp)=1$ for every compact open subgroup $U$ of $D$.

For these measures, every irreducible admissible complex representation
$\rho$ of $H$ restricts to an admissible representation on $G$. For any
Schwartz–Bruhat test $f$ on $H$, both $R(g)=f(j(g))$ and
$W_\kappa(h)=\kappa(q(h))f(h)$ are Schwartz–Bruhat tests on their
respective groups. With $t=j(1)$ the following integral converges absolutely
and satisfies

$$\int_{D^\vee}\Theta_{\rho,dh}(W_\kappa)\,\kappa(d)^{-1}\,d\kappa
=\operatorname{tr}\big((\rho\circ i)(R\,dg)\rho(t)\big).$$

The representation space may lie in any fixed universe. The chart
$j(g)=i(g)t$ puts the operator $\rho(t)$ on the right in the finite-rank
trace. For the extension at the top of p. 328 this operator is
$c^{-1}\widetilde\pi(t)$, so the formula includes the same scalar when
expressed in terms of the original twisted operator.
