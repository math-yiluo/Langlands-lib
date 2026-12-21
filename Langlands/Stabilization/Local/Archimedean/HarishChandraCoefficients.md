# Coefficients of Harish-Chandra's map along a twisted torus

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.1.5, the expansion (2) and the Lemma with its proof,
printed pp. 989–992 (PDF pp. 429–432). The definition of a sequence tending
to infinity along a base $\Delta$ is in IX.1.3, printed p. 985. The
identifier is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

The module `Langlands.Stabilization.Local.Archimedean.HarishChandraMap`
defines the map $\Gamma_\sigma:\mathrm{Sym}(\mathfrak q)\otimes
\mathrm{Sym}(\mathfrak h)\to U(\mathfrak g)$, the regular twists and
$D_\star(\sigma)=\det(1-\sigma\mid\mathfrak q)$; its Markdown page explains
the dictionary with the source, in which $\sigma=\operatorname{ad}\gamma$ for
$\gamma$ in a twisted maximal torus $\widetilde T$.

## From the twisted torus to the Lie algebra

In the source the coefficients $a_{k,l}(\gamma,V)$ are functions of
$\gamma\in\widetilde T_{\widetilde G\text{-reg}}(\mathbb C)$, and they
depend on $\gamma$ only through $\operatorname{ad}\gamma$. Fix
$\gamma_0\in\widetilde T(\mathbb C)$ with $\sigma_0=\operatorname{ad}
\gamma_0$. Every point of $\widetilde T(\mathbb C)$ is $t\gamma_0$ with
$t\in T(\mathbb C)$, every $t$ is $\exp X$ with $X\in\mathfrak t$, and
$\operatorname{ad}(t\gamma_0)=\operatorname{Ad}(\exp X)\circ\sigma_0$, where
$\operatorname{Ad}(\exp X)$ acts on the root space $\mathfrak g_\chi$ by
$e^{\chi(X)}$. The Lean statements use this parametrization.

- `IsWeightExponential H X τ` says that the Lie algebra automorphism $\tau$
  acts on every weight space $\mathfrak g_\chi$ by $e^{\chi(X)}$, so
  $\tau=\operatorname{Ad}(\exp X)=\exp(\operatorname{ad}X)$. Since
  $\mathfrak g$ is the sum of the weight spaces, $\tau$ is determined by
  $X$, and $\exp(\operatorname{ad}X)$ has this property. On $\mathfrak h$
  (weight $0$) it is the identity.
- `cartanRoots H` is the set of roots: nonzero weights with nonzero weight
  space. `AddSubgroup.closure (cartanRoots H)` is the root lattice.
- `IsHarishChandraExpansion H σ Y B V a` says
  $V=\sum_{k,l}a(k,l)\,\Gamma_\sigma(Y_k\otimes B_l)$ for a finitely
  supported family $a$, the expansion IX.1.5 (2) in the bases $Y$ of
  $\mathrm{Sym}(\mathfrak q)$ and $B$ of $\mathrm{Sym}(\mathfrak h)$. For a
  regular twist $\Gamma_\sigma$ is bijective (the statement of the module
  `HarishChandraMap`), so such an $a$ is unique; the statements quantify over
  every such $a$ and so do not presuppose that bijectivity.
- `IsUnitNormalized Y k₀` is the normalization of the source, "$Y_0=1$ and
  the constant term of $Y_k$ is zero for $k\ge1$", with $k_0$ in the role of
  $0$; the constant term is `TensorAlgebra.algebraMapInv`. Some normalization
  of this kind is needed: for a general basis the coefficient of a basis
  vector with zero constant term can pick up a multiple of the coefficient of
  $1$.

## Part (i): rationality

`HarishChandraCoefficientsRationalStatement`: let $\sigma_0$ normalize the
split Cartan subalgebra $\mathfrak h$ and let $\tau(X)=\operatorname{Ad}
(\exp X)$. For all bases $Y$, $B$, every $V\in U(\mathfrak g)$ and every
$(k,l)$ there are $n\in\mathbb N$ and finitely many $c_\mu\in\mathbb C$,
indexed by elements $\mu$ of the root lattice, such that for every
$X\in\mathfrak h$ with $\sigma_X=\tau(X)\circ\sigma_0$ a regular twist,
\[
 D_\star(\sigma_X)^n\,a_{k,l}(\sigma_X,V)=\sum_\mu c_\mu e^{\mu(X)} .
\]
This is Lemma (i) of the source: "$\gamma\mapsto D_\star(\gamma)^{n_{k,l}}
a_{k,l}(\gamma,V)$ extends to a polynomial on $\widetilde T(\mathbb C)$".
Pulled back along $X\mapsto\exp(X)\gamma_0$, a polynomial (regular function)
on $\widetilde T(\mathbb C)$ is a finite sum $\sum c_\mu e^{\mu(X)}$ over
characters $\mu$ of $T$. Because $a_{k,l}(\gamma,V)$ and $D_\star(\gamma)$
depend only on $\operatorname{ad}\gamma$, only characters trivial on the
centre occur, and these are the elements of the root lattice. The statement
asks for $\mu$ in the root lattice directly. It does not require
$\sigma_0$ itself to be regular.

A direct reason, different from the proof in the source: on the part of
degree at most $N$ of $\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}
(\mathfrak h)$ the matrix of $\Gamma_\sigma$ has polynomial entries in those
of $\sigma$, and for $\sigma=\sigma_X$ these are constants times
$e^{\chi(X)}$ with $\chi$ a root or $0$; its determinant is, up to sign, a
power of $D_\star(\sigma)$ (the associated graded map is induced by
$(\sigma-1)|_{\mathfrak q}\oplus\mathrm{id}_{\mathfrak h}$), and Cramer's
rule gives the claim. The source proves (i) by first restricting to
$T^{\theta,0}(\mathbb C)$ and then using the translations by
$(1-\theta)(T(\mathbb C))$ (its formula (10)).

## Part (ii): decay along a positive system

`HarishChandraCoefficientsLimitStatement`: let $\sigma$ normalize
$\mathfrak h$ and let $X_0\in\mathfrak h$ be real-regular
(`Langlands.Algebra.HarishChandra.IsRealRegular`: $\operatorname{Re}
\chi(X_0)\ne0$ for every root $\chi$), which fixes the positive system
$\{\chi:\operatorname{Re}\chi(X_0)>0\}$. Let $X_j\in\mathfrak h$ be fixed by
$\sigma$ with $\operatorname{Re}\chi(X_j)\to+\infty$ for every positive root
$\chi$, let $\tau_j=\operatorname{Ad}(\exp X_j)$, and suppose that every
$\sigma_j=\tau_j\circ\sigma$ is a regular twist. Let $V\in U(\mathfrak g)$
commute with every $\sigma$-fixed vector of $\mathfrak h$ and let $Y$ be
normalized with $Y_{k_0}=1$. Then for every $k\ne k_0$ and every $l$,
$a_{k,l}(\sigma_j,V)\to0$.

This is Lemma (ii) of the source in Lie algebra form:

- $t_j=\exp X_j$ runs over $T^{\theta,0}(\mathbb C)=\exp(\mathfrak t^\theta)$,
  since $\operatorname{ad}\gamma$ acts on $\mathfrak t$ by $\theta$ and so
  its fixed vectors in $\mathfrak t$ form $\mathfrak t^\theta$.
- Invariance of $V$ under the adjoint action of the connected torus
  $T^{\theta,0}(\mathbb C)$ is the same as commuting with
  $\mathfrak t^\theta$.
- The image of $t_j$ in $T'(\mathbb C)$ tends to infinity along $\Delta$ when
  $|\alpha_{T'}(t_j)|\to\infty$ for every $\alpha\in\Delta$ (p. 985). For
  $t\in T^{\theta,0}$, $\alpha_{T'}(t)$ is $\alpha(t)^{n_\alpha}$ or its
  square, and $|\alpha(\exp X)|=e^{\operatorname{Re}\alpha(X)}$; so the
  condition is $\operatorname{Re}\alpha(X_j)\to+\infty$ for the simple
  roots, equivalently for all positive roots. Every base $\Delta$ is the set
  of simple roots of a positive system $\{\operatorname{Re}\chi(X_0)>0\}$.
- The source assumes $\gamma$ and all $t_j\gamma$ regular; the statement
  assumes only that $\sigma$ normalizes $\mathfrak h$ and that the
  $\sigma_j$ are regular.

## The combined statement

`HarishChandraCoefficientsStatement` is the conjunction of the two parts.
This file states the lemma and does not prove it.
