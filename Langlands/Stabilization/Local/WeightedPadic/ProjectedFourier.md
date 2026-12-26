# Localized weighted characters along an induced family

Waldspurger, *La formule des traces locale tordue* (arXiv:1205.1100v2),
§6.4, pp. 134–135, proves that the function
$$
\phi_{f,b}(\tilde\pi)=\int_{\tilde{\mathcal A}_{\tilde M,F}}
  J^{\tilde G}_{\tilde M}(\tilde\pi,X,f)\,b(X)\,dX
$$
lies in the Paley–Wiener space of $\tilde M$ (assertion (7)), by reducing
to assertion (8): for $\tilde Q=\tilde LU_Q$ in $\mathcal F^{\tilde M}(\tilde M_0)$
and $\tau$ elliptic, $\nu\mapsto\phi_{f,b}(\mathrm{Ind}^{\tilde M}_{\tilde Q}(\tilde\pi_{\tau,\nu}))$
is of Paley–Wiener type on $i\tilde{\mathcal A}^*_{\tilde L,F}$. This module states
the Fourier computation behind (8) for a nonarchimedean field, where
heights form lattices, the imaginary dual groups are compact tori and a
Paley–Wiener function on such a torus is a trigonometric polynomial.

## The statement

Let $\Lambda$ (the heights of $\tilde M$) and $\Gamma_L$ (the heights of
$\tilde L$) be full lattices, $q:\Gamma_L\to\Lambda$ the projection, and $\iota$ a
homomorphism from the torus of $\Lambda$ to the torus of $\Gamma_L$ dual to $q$:
`phase Y (ι μ) = phase (q Y) μ`. Let $\sigma$ be the probability Haar
measure on the torus of $\Lambda$. Let $R$ be a finite set, and for $m\in R$
let $q'_m:\Gamma_L\to B_m$ be an additive map, $d_m\in\mathbb C$, $c_m:\Gamma_L\to\mathbb C$
absolutely summable and $S_m\subset B_m$ finite. Suppose
$$
W(\nu)=\sum_{m\in R} d_m\sum_{Y\in\Gamma_L} c_m(Y)\,e^{\langle\nu,Y\rangle},
$$
where $e^{\langle\nu,Y\rangle}$ is `phase Y ν`, and that for every $m$ with
$d_m\ne 0$:

* $c_m(Y)\ne 0$ implies $q'_m(Y)\in S_m$;
* $Y\mapsto(q(Y),q'_m(Y))$ is injective.

Then for every finitely supported $b:\Lambda\to\mathbb C$, the function
$Y\mapsto b(q(Y))\sum_m d_m c_m(Y)$ is finitely supported and, for every
$\nu$,
$$
\sum_{X\in\Lambda} b(X)\int e^{-\langle\lambda,X\rangle}\,W(\nu+\iota\mu)\,d\sigma(\mu)
 =\sum_{Y\in\Gamma_L} b(q(Y))\Big(\sum_m d_m c_m(Y)\Big)e^{\langle\nu,Y\rangle},
$$
with $\lambda=i\mu$ and $e^{-\langle\lambda,X\rangle}$ written `phase (-X) μ`.

## Relation to the source

In the application $W(\nu)=J^{\tilde G}_{\tilde M}(\mathrm{Ind}^{\tilde M}_{\tilde Q}(\tilde\pi_{\tau,\nu}),f)$.
Twisting the induced representation by $\lambda\in i\mathcal A^*_{\tilde M,F}$ gives
$\mathrm{Ind}^{\tilde M}_{\tilde Q}(\tilde\pi_{\tau,\nu+\lambda})$, which is
$W(\nu+\iota\mu)$; so the integral is the coefficient
$J^{\tilde G}_{\tilde M}(\mathrm{Ind}^{\tilde M}_{\tilde Q}(\tilde\pi_{\tau,\nu}),X,f)$
and the left side is
$\phi_{f,b}(\mathrm{Ind}^{\tilde M}_{\tilde Q}(\tilde\pi_{\tau,\nu}))$. The index
$m$ runs over the Levi subspaces $\tilde M'\in\mathcal L(\tilde L)$, $d_m$ is
$d^{\tilde G}_{\tilde L}(\tilde M,\tilde M')$, and the expression of $W$ as
$\sum_m d_m K_m$ with
$K_m(\nu)=J^{\tilde M'}_{\tilde L}(\tilde\pi_{\tau,\nu},f_{\tilde P'})$ is the
descent formula of Lemma 5.4(iv). The coefficients
$c_m(Y)=J^{\tilde M'}_{\tilde L}(\tilde\pi_\tau,Y,f_{\tilde P'})$ are rapidly
decreasing by (6), hence absolutely summable, and their support projects
by $q'_m:Y\mapsto Y_{\tilde M'}$ into a finite set, again by (6). When
$d^{\tilde G}_{\tilde L}(\tilde M,\tilde M')\ne 0$ one has
$\mathcal A^{\tilde M}_{\tilde L}\cap\mathcal A^{\tilde M'}_{\tilde L}=0$, which gives
the injectivity of $Y\mapsto(Y_{\tilde M},Y_{\tilde M'})$. For this fixed $m$,
Waldspurger's function $\Psi$ on p. 135 is $\Psi_m(Y)=b(q(Y))\,c_m(Y)$.
Here $b$ denotes his $\bar b$ because $\phi_{f,b}$ is defined directly as
the sum $\sum_X b(X)J^{\tilde G}_{\tilde M}(\tilde\pi,X,f)$. The descent
formula on p. 134 weights each such term by its Jacobian $d_m$, giving
the total coefficient $\sum_m d_m\Psi_m(Y)=b(q(Y))\sum_m d_m c_m(Y)$.

This file states the theorem and does not prove it. The representation
theory (the descent formula, assertion (6) for the Levi subspaces
$\tilde M'$ and the vanishing of $d^{\tilde G}_{\tilde L}$ off transverse pairs)
enters only through the hypotheses on $W$, $c_m$, $S_m$ and $q'_m$. The
intended proof expands $W(\nu+\iota\mu)$ termwise, uses the orthogonality
of the phases on the torus of $\Lambda$, and finiteness of the fibres
given by injectivity.
