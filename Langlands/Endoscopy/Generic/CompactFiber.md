# Twisted fibers on compact neighborhoods

Write $q(g,m)=g\iota(m)\theta(g)^{-1}$ and $A(y)=ay\theta(a)^{-1}$. In `TwistedFibers` the push of a tensor vanishes off the image of its support restricted to $G\times V$. At $q(g,m)$ with $m\in V$ its value is
$$ P(u,b)(q(g,m))=\delta^{-1}\int_H u(g\iota(j))b(j^{-1}mj)\,d\nu(j). $$
This assumes the pointwise fiber formula on the whole indicated domain. In Varma, *On descent and the generic packet conjecture*, Proposition 4.8(a) identifies the fiber measure for semisimple points. Remark 4.9 and the calculation in Lemma 5.17 motivate the formula used here, with $\delta=D(\theta)$ and the conjugating variable inverted. Existence and analytic properties of the submersion are separate inputs.

`CompactFiberStatement` also assumes the adjoint identity `IsTwistedPush`, two-sided Haar measure $\mu$ on $G$, Haar measure $\nu$ on $H$, and $\theta\iota=\iota$. Take compact open subgroups $J,K\subset G$ and $L\subset H$ with $K,L$ the subgroups of the compact types $C,c$. Assume $L=\iota^{-1}J\subset V$, $\mu(K)=\delta\mu(J)$ and $A(q(J,L))\subset K$. The conclusion first gives $q(J,L)=A^{-1}(K)$.

Suppose a locally constant weight $w$ on $G$ satisfies
$$ \eta_C(A(q(g,m)))^{-1}=w(g)\eta_c(m)^{-1} \qquad (g\in J,\ m\in L). $$
There is a test $v$ with mass $\mu(J)^{-1}\int_J w\,d\mu$ such that $P(v,c.f)=C.f\circ A$. This is the weighted comparison used in `TwistedIsolation` once the mass is evaluated. The weight relation abstracts the character calculation in Varma, Lemma 5.28(a). It leaves the lattice inclusion, volume ratio and character factorization explicit.
