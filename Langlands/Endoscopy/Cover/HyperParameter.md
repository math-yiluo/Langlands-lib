# Hypercocycle parameters and changes of central presentation

`HyperParameterStatement` relates the correction in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Construction 2.3.1, p. 21, to the system of L-groups in (2.6.2), p. 33, used for the endoscopic embedding in §3.1. The statement is about continuous character cochains before passage to conjugacy classes.

Let $N\xrightarrow{f}Y\xrightarrow{g}M\to 0$ be exact at $Y,M$, with group actions and equivariant maps. Write $f^*,g^*$ for pullback of complex characters. For a hypercocycle $p=(z,c)$ and a continuous homomorphism $q:W\to\Gamma$, `HyperParameter p q` consists of continuous cochains $v$ on $W$ with values in the dual of $Y$ satisfying
$$
 v(ww')=v(w)\,{}^{q(w)}v(w')\,z(q(w),q(w')),\qquad
 f^*v(w)\,c(q(w))=1.
$$
The second equation is triviality of the corrected cochain on the simply connected torus in the torus application.

Take a normalized locally constant lift $l$ of $c$ and a central two-cocycle $t$ with $g^*t=z/(\partial l)$. The statement gives a unique equivalence from `ParameterCochain t q` to `HyperParameter p q` characterized by
$$
 g^*u(w)=v(w)\,l(q(w)).
$$
For a second presentation $(k,t')$, any continuous cochain $b$ with $g^*b=(l^{-1}k)\circ q$ satisfies the transition identity of `CoveredLGroup.IsTransition`. Two central parameters correspond to the same $v$ exactly when $u'=u b$. The two presentations are inputs, as are the lattice maps. In particular the calculation applies when the pair has order dividing two and the central representative has a different order.
