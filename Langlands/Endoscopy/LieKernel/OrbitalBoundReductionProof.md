# Harish-Chandra's bound on one Cartan from local boundedness: the proof

`orbitalBoundReduction` proves [`OrbitalBoundReductionStatement`](OrbitalBoundReduction.md): `CartanPropernessStatement` and `OrbitalLocalBoundStatement` together imply `OrbitalBoundStatement`, in every universe `u`. The argument is the reduction in Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras* (Clay Mathematics Proceedings 4, 2005), proof of Theorem 17.10, pp. 466–467: a locally bounded function on $\mathfrak t$ with compact support is bounded.

## The compactness step

`OrbitalBoundReduction.exists_bound_of_locallyBounded`: let $K$ be a compact subset of a topological space $E$, $p$ a predicate on $E$ and $g:E\to\mathbb R$. If every $z\in K$ has a neighbourhood $U_z$ and a constant $c_z$ with $g(y)\le c_z$ for all $y\in U_z$ satisfying $p$, then one constant $c$ satisfies $g(y)\le c$ for all $y\in K$ satisfying $p$. The proof chooses $U_z$ and $c_z$, extracts a finite subcover $U_{z_1},\dots,U_{z_n}$ of $K$ (`IsCompact.elim_nhds_subcover'`), and takes $c=\sum_i\max(0,c_{z_i})$.

## The main proof

Fix the data of `OrbitalBoundStatement`: the group $G$, the kernel data $P$ with coherent measures, a test $f$ and a regular $X$ with Cartan $\mathfrak t$ (`Cartan G x`) and torus $T(F)$ (`torus G x`).

1. The topological support $\omega=\operatorname{tsupport} f$ is compact, since Schwartz–Bruhat functions have compact support (`SchwartzBruhat.hasCompactSupport`). `CartanPropernessStatement` gives a compact $C\subseteq\mathfrak t$ such that $v\in C$ whenever $\operatorname{Ad}(g)v\in\omega$ for some $g\in G(F)$. Its image in $\mathfrak g$ under the inclusion is compact.
2. `OrbitalLocalBoundStatement` gives, at each point of this image, a neighbourhood and a constant bounding $\|J_G(Y,f)\|$ at the regular $Y$ in the neighbourhood with `torus G y = torus G x`. The compactness step, with $p(Y)$ the conjunction of these two conditions, gives one constant $c$ for all such $Y$ in the image of $C$.
3. The bound is $\max(1,c)>0$. Let $Y$ be regular with `torus G y = torus G x`. If $J_G(Y,f)=0$ there is nothing to prove. Otherwise:
   - $Y\in\mathfrak t$: since $[Y,Y]=0$, $Y$ lies in its own Cartan, and `OrbitMeasuresProof.cartan_le` gives `Cartan G y ≤ Cartan G x` from `torus G y ≤ torus G x`.
   - Some $g\in G(F)$ has $f(g^{-1}\cdot Y)\neq 0$: otherwise the orbit function `ActionOrbital.orbitFunction` of $f$ at $Y$ vanishes on every coset, so the orbital integral in `Kernel.J` is the integral of zero.
   - So $g^{-1}\cdot Y\in\operatorname{supp} f\subseteq\omega$, hence $Y\in C$ by step 1, and $\|J_G(Y,f)\|\le c\le\max(1,c)$ by step 2.

Harish-Chandra, *Harmonic analysis on reductive p-adic groups* (notes by G. van Dijk, LNM 162, 1970), Part VI, proof of Lemma 29, p. 68, uses the same reduction, with the Corollary of Lemma 28 in place of `CartanPropernessStatement`.
