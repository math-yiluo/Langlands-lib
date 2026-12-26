# Harish-Chandra's bound on one Cartan from local boundedness

`OrbitalBoundReductionStatement` is the implication

$$\texttt{CartanPropernessStatement}\ \Longrightarrow\ \texttt{OrbitalLocalBoundStatement}\ \Longrightarrow\ \texttt{OrbitalBoundStatement},$$

all three taken in the same universe `u` of the base field. They concern a connected reductive group $G$ over a nonarchimedean local field $F$ of characteristic zero, with Lie algebra $\mathfrak g$ (`Space G`), a regular semisimple $X\in\mathfrak g$ with centralizer $T(F)$ (`torus G x`) and Cartan subalgebra $\mathfrak t=\ker\operatorname{ad}(X)$ (`Cartan G x`), and the normalized orbital integrals $J_G(Y,f)$ (`Kernel.J`) for coherent measures.

- [`CartanPropernessStatement`](CartanCompactness.md): for every compact $\omega\subseteq\mathfrak g$ there is a compact $C\subseteq\mathfrak t$ containing every $Y\in\mathfrak t$ with $\operatorname{Ad}(g)Y\in\omega$ for some $g\in G(F)$.
- [`OrbitalLocalBoundStatement`](OrbitalLocalBound.md): every $H\in\mathfrak t$ has a neighbourhood $U$ in $\mathfrak g$ on which $|J_G(Y,f)|$ is bounded at the regular semisimple $Y\in U$ with centralizer $T(F)$.
- [`OrbitalBoundStatement`](OrbitalBound.md): $|J_G(Y,f)|\le c$ for one constant $c>0$ and all regular semisimple $Y$ with centralizer $T(F)$.

The step from the two hypotheses to the bound is the following argument. Take $\omega=\operatorname{supp} f$ and let $C$ be the compact subset of $\mathfrak t$ given by properness. If $J_G(Y,f)\neq 0$ for a regular semisimple $Y$ with centralizer $T(F)$, then $Y\in\mathfrak t$ and $f(\operatorname{Ad}(g)Y)\neq 0$ for some $g\in G(F)$, so $Y\in C$. The local bounds at the points of $C$ hold on finitely many of their neighbourhoods covering $C$, and the largest of these finitely many constants, or $1$, bounds $|J_G(Y,f)|$ everywhere.

## Source

R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (Clay Mathematics Proceedings 4, 2005), proof of Theorem 17.10, pp. 466–467: "$X\mapsto I_X(f)$ is locally bounded on $\mathfrak t$. Boundedness will then follow once we have proved that $X\mapsto I_X(f)$ is compactly supported on $\mathfrak t$", where compact support on $\mathfrak t$ comes from the properness of $\mathfrak t\to(\mathfrak t/W)(F)$. Harish-Chandra, *Harmonic analysis on reductive p-adic groups* (notes by G. van Dijk, LNM 162, 1970), Part VI, proof of Lemma 29, p. 68, makes the same reduction by the Corollary of Lemma 28, p. 68: $\Phi_f(H)=0$ for $H\in\mathfrak a'$ outside a compact subset of $\mathfrak a$.

This file states the implication and does not prove it.
