# Local boundedness of normalized orbital integrals on one Cartan

Let $G$ be a connected reductive group over a nonarchimedean local field $F$ of characteristic zero, with Lie algebra $\mathfrak g=\operatorname{Lie}(G)(F)$ (`Space G`). Give $G(F)$ a Haar measure and the regular centralizers a coherent system of Haar measures (`CoherentMeasures`), and let $J_G(Y,f)$ be the [normalized orbital integral](Comparison.md) `Kernel.J`, as in [OrbitalBound](OrbitalBound.md):
$$J_G(Y,f)=|D(Y)|_F^{1/2}\int_{G(F)/G_Y(F)} f(\operatorname{Ad}(g)Y)\,d\dot g$$
for regular semisimple $Y$, with the quotient measure determined by the two Haar measures, and $J_G(Y,f)=0$ otherwise.

Fix a regular semisimple $X\in\mathfrak g$ (`Regular G x`), with centralizer $T(F)$ in $G(F)$ (`torus G x`) and Cartan subalgebra $\mathfrak t=\ker\operatorname{ad}(X)$ (`Cartan G x`).

`OrbitalLocalBoundStatement` asserts: for every Schwartz–Bruhat test $f$ on $\mathfrak g$, every such $X$ and every $H\in\mathfrak t$, regular or not, there are a neighbourhood $U$ of $H$ in $\mathfrak g$ and a real constant $c$ with $|J_G(Y,f)|\le c$ for every regular semisimple $Y\in U$ whose centralizer in $G(F)$ is $T(F)$.

The regular semisimple $Y$ with centralizer $T(F)$ are the regular elements of $\mathfrak t$ (see [OrbitalBound](OrbitalBound.md)), and the neighbourhoods of $H$ in $\mathfrak t$ for the subspace topology are the traces on $\mathfrak t$ of the neighbourhoods of $H$ in $\mathfrak g$. So the statement says that $Y\mapsto J_G(Y,f)$ on the regular elements of $\mathfrak t$, extended by $0$ to all of $\mathfrak t$, is a locally bounded function on $\mathfrak t$. The points that matter are the singular elements of $\mathfrak t$, above all $H=0$.

## Source

R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (Clay Mathematics Proceedings 4, 2005), proof of Theorem 17.10, p. 466: "Boundedness in a sufficiently small neighborhood of any $S\in\mathfrak t$ follows from the Shalika germ expansion (17.11.1) about $S$ together with the local boundedness of normalized Shalika germs on $H=G_S$. Thus $X\mapsto I_X(f)$ is locally bounded on $\mathfrak t$." Here $I_X(f)$ is the normalized orbital integral, and local boundedness on $\mathfrak t$ is defined in §17.13–17.14, p. 466: every $S\in\mathfrak t$ has a neighbourhood $U$ in $\mathfrak t$ such that the function is bounded on $U\cap\mathfrak t_{\mathrm{reg}}$. The local boundedness of the normalized Shalika germs is Theorem 17.9, p. 466, proved by induction on $\dim G$ and homogeneity.

Harish-Chandra, *Harmonic analysis on reductive p-adic groups* (notes by G. van Dijk, LNM 162, 1970), Part VI, §2, proof of Lemma 29, p. 68, uses the same local form: given $H_0\in\mathfrak a$, one chooses a neighbourhood $V$ of $H_0$ in $\mathfrak a$ with $\sup_{H\in V\cap\mathfrak a'}|\Phi_f(H)|<\infty$. There $f$ is assumed to vanish near the nilpotent cone; the local bound at $H_0\neq 0$ is case (i) of that proof, pp. 69–70, by descent to the centralizer of $H_0$. For general $f$ the local bound is contained in Theorem 13 itself (p. 64), a bound on all of $\mathfrak a'$.

This file states the local bound and does not prove it.
