# Integrating a weight error on a fixed Cartan

`CartanErrorStatement` isolates the integration step in the comparison of
two weights. It is a Lie algebra version of the estimate in Arthur,
*A local trace formula* (1991), §4, pp. 32–33, (4.10)–(4.11), for use with
the Cartan terms in Waldspurger, *Une formule des traces locale pour les
algèbres de Lie p-adiques* (1995), V.3, pp. 63–64. The ordinary orbital
bound `LieKernel.OrbitalBoundStatement` is a hypothesis.

Let $G$ be connected reductive over a nonarchimedean local field $F$ of
characteristic zero. Fix a regular semisimple $x\in\operatorname{Lie}(G)(F)$,
its rational centralizer $T$, and the corresponding Cartan $\mathfrak t$.
There is an $\varepsilon>0$ depending only on these data. For a kernel with
coherent measures, write $\nu$ for the quotient measure at $x$ on
$Q=T\backslash G(F)$. Fix two Schwartz–Bruhat tests $f,g$ on the Lie algebra,
an additive Haar measure $dZ$ on $\mathfrak t$, and a natural number $m$.
There is a constant $B\ge 0$ with the following property.

Take $R,\delta,C\ge 0$ and a measurable $W:Q^2\to\mathbb C$.
Write $D(z)=|D^G(z)|_F$ for the full absolute Lie discriminant.
Suppose that for regular $z\in\mathfrak t$ and $p,q\in G(F)$ with
$f(\operatorname{Ad}(p^{-1})z)g(\operatorname{Ad}(q^{-1})z)\ne 0$ one has

$$
|W(Tp,Tq)|\le C\left(\delta+
  \mathbf 1_{0<D(z)\le e^{-R}}(1+|\log D(z)|)^m\right).
$$

On this regular set form

$$
J(z)=D(z)\int_{Q^2}
  f(\operatorname{Ad}(p^{-1})z)g(\operatorname{Ad}(q^{-1})z)
  W(Tp,Tq)\,d\nu(Tp)\,d\nu(Tq)
$$

and extend by zero. The inner integral converges absolutely for each regular
$z$. The function $J$ is integrable and

$$
\int_{\mathfrak t}|J(z)|\,dZ\le BC(\delta+e^{-\varepsilon R}).
$$

The estimate applies to a difference of weights once the displayed bound on
the joint support is known. The bound itself depends on the choice of weights.
