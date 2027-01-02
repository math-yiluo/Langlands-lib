# A torus conjugated by a simple root pole

This module supplies the local group calculation for the order-one case of
`SimpleBaseTransferStatement`. It uses the integral split torus from
`LocalLevi.ToralModel`, the root parameter lattice in `ToralRootIntegrality`
and the ramified stage and coroot calculation in `RamifiedRootStage` and
`RamifiedPoleScale`.

Let $\Omega$ be the separable closure of the local field $F$, and normalize
$\nu$ by giving a uniformizer of $F$ value one. Let $T$ be the pinned split
torus over $\Omega$, with inclusion $j$ in the split Levi, and let $K$ be
the group of points of the split integral model. For a lifted root $\alpha$
write $u$ for its upper root parametrization. Suppose the characteristic
$p$ is odd and the pole $s$ has order $-1$ in a ramified root stage.
`LocalLevi.ToralModel.pole_torus_criterion` proves

$$
 u(s)^{-1}j(t)u(s)\in K
 \quad\Longleftrightarrow\quad
 \left(\forall\chi\in X^*(T),\ \nu(\chi(t))=0\right)
 \ \land\ \nu(\alpha(t)-1)\geq \tfrac12 .
$$

First, `split_torus_criterion` detects integrality of $j(t)$ using all
characters. A closed split torus in the model gives coordinates in which
integrality means that every projection lifts to a unit of the ring.
The coordinate projections generate the character lattice over $\mathbb Z$,
so all character values then lift to units. A field unit lifts to a ring
unit precisely when it and its inverse are integral, equivalently when its
valuation is zero. Pullback along the generic torus isomorphism transports
this test to the pinned torus.

Root equivariance rewrites the conjugate as $u(x)j(t)$ with
$x=(\alpha(t)-1)s$. To separate its factors, `root_separate` uses a unit
$z$ with $z^2=-1$, supplied by the pole scaling lemma applied to $1$ and
$-1$. The coroot value $d=\alpha^\vee(z)$ is integral, commutes with $j(t)$
and conjugates $u(x)$ to $u(-x)$ by `SL2.root_action`. If $u(x)j(t)$ is
integral, so is $u(-x)j(t)$. Taking their quotient gives $u(x)^2\in K$.
Since $u(x)^p=1$ and $p$ is odd, `PoleTorus.separate` recovers $u(x)\in K$
and then $j(t)\in K$. The converse follows by multiplication.

Finally, `upper_integral_iff` makes the root condition $0\leq\nu(x)$.
The inverse of the pole has the same stage order as a uniformizer, so its
valuation over $F$ is $1/2$. Multiplication by $s$ and $s^{-1}$ gives the
stated bound, including the case $\alpha(t)=1$.
