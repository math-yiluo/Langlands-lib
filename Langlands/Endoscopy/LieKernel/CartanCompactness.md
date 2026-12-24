# Compactness on regular Cartan subalgebras

Let $G$ be a connected reductive group over a nonarchimedean local field $F$ of characteristic zero, with Lie algebra $\mathfrak g = \operatorname{Lie}(G)(F)$ (`Space G`), on which $G(F)$ (`rationalPoints G`) acts by the adjoint action $g\cdot Y = \operatorname{Ad}(g)Y$. Fix a regular semisimple $X\in\mathfrak g$ (`Regular G x`). Write $\mathfrak t$ for its centralizer $\ker\operatorname{ad}(X)$ in $\mathfrak g$ (`Cartan G x`, a Cartan subalgebra with the subspace topology), and $T(F)$ for its stabilizer in $G(F)$ (`torus G x`, the rational points of the maximal torus centralizing $X$).

## `CompactnessLemmaStatement`

There is a neighbourhood $U$ of $X$ in $\mathfrak g$ with the following property. For every compact set $\omega\subseteq\mathfrak g$ there is a compact set $C\subseteq G(F)$ such that, whenever $Y\in\mathfrak t\cap U$ and $g\in G(F)$ satisfy $\operatorname{Ad}(g)Y\in\omega$, one has $g\in C\,T(F)$, that is $g = ct$ with $c\in C$ and $t\in T(F)$.

Equivalently, the set of cosets $gT(F)$ with $\operatorname{Ad}(g)(\mathfrak t\cap U)\cap\omega\neq\emptyset$ is relatively compact in $G(F)/T(F)$: a compact subset of $G(F)/T(F)$ is the image of a compact subset of $G(F)$, because $G(F)$ is locally compact and the quotient map is open.

This is Harish-Chandra's compactness lemma on the Lie algebra: Harish-Chandra, *Harmonic analysis on reductive p-adic groups* (notes by G. van Dijk, LNM 162, 1970), Part VI, §1, Lemma 25, p. 64, applied with $H_0 = X$, whose centralizer $\Xi$ is $T(F)$; and R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (Clay Mathematics Proceedings 4, 2005), Lemma 15.1, p. 457, applied with $H = T$ and with $\omega_H$ the closure of $\mathfrak t\cap U$, a compact set of regular elements of $\mathfrak t$ when $U$ is a small enough compact open neighbourhood of $X$. Harish-Chandra writes $V^x\cap\omega=\emptyset$ unless $x^*\in C^*$ for a compact $C^*\subseteq G/\Xi$; the statement here lifts $C^*$ to $G(F)$ as above.

## `CartanPropernessStatement`

For every compact set $\omega\subseteq\mathfrak g$ there is a compact set $C\subseteq\mathfrak t$ containing every $Y\in\mathfrak t$, regular or not, such that $\operatorname{Ad}(g)Y\in\omega$ for some $g\in G(F)$.

This is the step of Kottwitz, loc. cit., proof of Theorem 17.10, pp. 466–467, that establishes compact support on $\mathfrak t$. The adjoint quotient $\pi_G:\mathfrak g\to A_G(F)=(\mathfrak t/W)(F)$ is constant on adjoint orbits, so it sends every such $Y$ into the compact set $\pi_G(\omega)$. The restriction of $\pi_G$ to $\mathfrak t$ is induced by the finite morphism $\mathfrak t\to\mathfrak t/W$, so it is a proper map of locally compact Hausdorff spaces, and $C$ can be taken to be the inverse image of $\pi_G(\omega)$ in $\mathfrak t$. Kottwitz, loc. cit., §15.2, p. 458, also uses the properness of $\mathfrak t\to A_G(F)$.

## `CartanCompactnessStatement`

The conjunction of the two statements. They are the inputs from which Kottwitz, loc. cit., derives local constancy on $\mathfrak t_{\mathrm{reg}}$ (proof of Theorem 17.11, p. 467, with Lemma 15.1) and compact support on $\mathfrak t$ (proof of Theorem 17.10) of normalized orbital integrals; see `OrbitalsStatement` in [Orbitals](Orbitals.md).
