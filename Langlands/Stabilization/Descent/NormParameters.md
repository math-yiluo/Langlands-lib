# Geometric torus parameters over a twisted class

Let $K$ be algebraically closed of characteristic zero. Take a geometric
`NormChart` for two twisted groups, with automorphisms $\alpha$ and
$\theta$, chosen origins $e,e'$, pinned maximal tori $T,T'$ and quotient
map $\xi\colon T\to T'$. For $p\in G(K)$, `normParameters` is the set
$$
\{\xi(t)\mid t\in T(K),\quad x^{-1}t e\,\alpha(x)=p
\text{ for some } x\in G(K)\}.
$$
The endoscopic representative attached to a parameter $u$ is $ue'$ in
the endoscopic chart.

`NormParametersStatement` says that this set is finite if a positive
power of $\alpha$ is inner. Both groups and the data relating the twist
to the torus are supplied by `NormChart`. No compatibility of the
endoscopic Weyl group with the source Weyl group is needed to bound this
set.

The motivation is the parameter description of geometric semisimple
classes in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.5.1, pp. 692–693. There the source parameters are
taken modulo the fixed Weyl group and the target parameters modulo the
endoscopic Weyl group. This derived assertion bounds the possibilities
already on $T'$, before the latter quotient. A positive power of the
pinned automorphism is conjugation by a torus point. Taking that power
reduces the bound to ordinary conjugacy inside $T$ and finite fibres of
a power map on $T'$. The statement concerns geometric points alone.
