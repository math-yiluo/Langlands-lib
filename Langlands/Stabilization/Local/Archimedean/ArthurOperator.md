# Arthur's differential operators on a twisted torus

## Sources

- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, identifier `moeglin-waldspurger-2016-twisted-stabilization-2`,
  SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`:
  - IX.1.3, printed pp. 985–986 (PDF pp. 425–426): $T'=T/(1-\theta)T$,
    $\widetilde T'=\widetilde T/(1-\theta)T$; a sequence $t'_k\in T'(\mathbb C)$
    tends to infinity along a $\theta$-stable base $\Delta$ if
    $|\alpha_{T'}(t'_k)|\to\infty$ for every $\alpha\in\Delta$, and
    $\lim_{\gamma'\to_\Delta\infty}\varphi(\gamma')=c$ means
    $\varphi(t'_k\gamma')\to c$ for every (equivalently, for one)
    $\gamma'\in\widetilde T'(\mathbb C)$ and every such sequence with
    $t'_k\gamma'$ regular. For a basis $\mathcal B$ of
    $\mathrm{Sym}(\mathfrak t)_{\theta,\omega}$ one writes uniquely
    $\delta^{\widetilde G}_{\widetilde M}(z)=\sum_{U\in\mathcal B}
    q^{\widetilde G}_{\widetilde M}(U;z)\,\partial_U$. Proposition (p. 986):
    if $\widetilde M\ne\widetilde G$, then (i) each
    $q^{\widetilde G}_{\widetilde M}(U;z)$ is the restriction to
    $\widetilde T_{\widetilde G\text{-reg}}(\mathbb R)$ of a regular rational
    function on $\widetilde T'_{\widetilde G\text{-reg}}(\mathbb C)$, and (ii)
    $\lim_{\gamma'\to_\Delta\infty}q^{\widetilde G}_{\widetilde M}(U;\gamma',z)=0$
    for every base $\Delta$.
  - IX.1.4, printed pp. 986–988 (PDF pp. 426–428): the values
    $(\alpha)(\gamma)$, the function
    $D^{\widetilde G}_\star(\gamma)=\prod_{\alpha\in\Sigma(T)_\theta}
    (1-(\alpha)(\gamma))$, the operators
    $\partial_{H,\star}=(D^{\widetilde G}_\star)^{1/2}\circ\partial_H\circ
    (D^{\widetilde G}_\star)^{-1/2}$ for $H\in\mathrm{Sym}(\mathfrak t)$ and
    their coefficients $\partial_{H,\star}=\sum_{U\in\mathcal B}b(U;H)\,
    \partial_U$; Lemma (p. 987): each $b(U;H)$ is a linear combination of
    products of the functions $\gamma\mapsto(1-(\alpha)(\gamma))^{-m}$,
    $m\in\mathbb N$, $\alpha\in\Sigma(T)_\theta$, $\alpha>0$. In the proof,
    (1) $\partial_H(\alpha)(\gamma)=-\langle N_\alpha,H\rangle(\alpha)(\gamma)$
    and (3)
    $\partial_{H,\star}=\partial_H+\sum_{\alpha>0}\langle N_\alpha,H\rangle
    (\tfrac12-(1-(\alpha)(\gamma))^{-1})$ for $H\in\mathfrak t$.
  - IX.1.5, printed pp. 988–991 (PDF pp. 428–431): Harish-Chandra's map
    $\Gamma_\gamma$ and the expansion
    $z=\sum_{k,l}a_{k,l}(\gamma,z)\,\Gamma_\gamma(Y_k\otimes H_l)$; Lemma (i)
    and (ii) (p. 989).
  - IX.1.6, printed pp. 991–994 (PDF pp. 431–434): Arthur's formula (1)
    $\delta^{\widetilde G}_{\widetilde M}(\gamma,z)=\sum_{k,l}
    c^{\widetilde G}_{\widetilde M}(Y_k)\,a_{k,l}(\gamma,z)\,
    \partial_{H_l,\star}(\gamma)$ (p. 993, after Arthur 1988, Lemma 12.1),
    formula (2) for $q^{\widetilde G}_{\widetilde M}(U;\gamma,z)$ and the
    proof of the Proposition of IX.1.3 (pp. 993–994).

Harish-Chandra's map $\Gamma_\sigma$ is `symmetricHarishChandraMap` and
$D_\star$ is `starDiscriminant`, both in
`Langlands/Stabilization/Local/Archimedean/HarishChandraMap.lean`; the
expansions are `IsHarishChandraExpansion`, the roots `cartanRoots` and the
adjoint action of $\exp X$ is described by `IsWeightExponential`, in
`Langlands/Stabilization/Local/Archimedean/HarishChandraCoefficients.lean`;
$(\alpha)(\gamma)$ is `twistRootValue` and the symbol
$\sum_{k,l}c^{\widetilde G}_{\widetilde M}(Y_k)\,a_{k,l}\,H_l$ is
`RealLeviDatum.arthurSymbol`, in
`Langlands/Stabilization/Local/Archimedean/ArthurCasimir.lean`; the partial
derivative $\partial/\partial v_j$ is `euclideanPartial` of
`Langlands/Stabilization/Local/Archimedean/SingularDerivativeBound.lean`.

## Coordinates

As in `HarishChandraCoefficients.lean`, the twisted torus is seen through
the adjoint actions of its points: a point $\gamma_0$ gives an automorphism
$\sigma_0$ of $\mathfrak g$ normalizing the split Cartan subalgebra
$\mathfrak h$, the point $\exp(X)\gamma_0$ ($X\in\mathfrak h$) gives
$\sigma_X=\tau(X)\circ\sigma_0$, where $\tau(X)$ acts on each root space
$\mathfrak g_\chi$ by $\exp\chi(X)$. A basis $e$ of $\mathfrak h$ gives real
coordinates $v\in\mathbb R^n$ through $X=\sum_iv_ie_i$ (`torusPoint`); when
$e$ is a basis of the Lie algebra of $T(\mathbb R)$, the map
$v\mapsto\exp(X)\gamma_0$ is a local chart of $\widetilde T(\mathbb R)$ at
$\gamma_0$. Functions on the twisted torus near $\gamma_0$ are functions of
$v$, and

- $D_\star$ becomes `torusDiscriminant`, $v\mapsto D_\star(\sigma_X)$;
- the regular set becomes `torusRegular`, the $v$ with $\sigma_X$ a regular
  twist (`IsRegularTwist`); since $\sigma_X$ preserves $\mathfrak h$ and the
  sum $\mathfrak q$ of the root spaces, this is the open set where
  $D_\star(\sigma_X)\ne0$;
- $(\alpha)(\gamma)$ at $\gamma=\exp(X)\gamma_0$ is
  `twistRootValue H (torusTwist σ₀ τ (torusPoint e v)) χ`; it equals
  $\epsilon\exp N_\chi(X)$ with $N_\chi$ the sum of the roots in the
  $\sigma_0$-orbit of $\chi$ and $\epsilon$ independent of $X$.

The invariant derivative $\partial_H$ of MW, for $H\in\mathfrak t$, is the
derivative for left translations, $(\partial_Hf)(\gamma)=
\frac{d}{dt}f(\exp(-tH)\gamma)|_{t=0}$: this is the sign for which MW's
formula (1), $\partial_H(\alpha)(\gamma)=-\langle N_\alpha,H\rangle
(\alpha)(\gamma)$, holds. In the coordinates, $\partial_{e_j}$ is therefore
$-\partial/\partial v_j$ (`torusPartial`).

## Definitions

- `operatorMonomial D m φ` is $D_0^{m_0}\circ\cdots\circ D_{n-1}^{m_{n-1}}$
  applied to $\varphi$, and `operatorPolynomial D P φ` is
  $P(D_0,\dots,D_{n-1})\varphi$, monomial by monomial, for a complex
  polynomial $P$ in $n$ variables. The operators used below commute on
  smooth functions on the regular set, so the order of the factors does not
  matter there.
- `torusPartial j` is $\partial_{e_j}=-\partial/\partial v_j$.
- `starPartial D j` is
  $\partial_{e_j,\star}\varphi=-\partial\varphi/\partial v_j
  +\tfrac12\,(\partial D/\partial v_j)\,D^{-1}\varphi$. For any smooth
  square root $D^{1/2}$ of $D$ near a point where $D\ne0$,
  $D^{1/2}\partial_{e_j}(D^{-1/2}\varphi)=\partial_{e_j}\varphi
  -\tfrac12(\partial_{e_j}D)D^{-1}\varphi$, which is this expression; so it
  is MW's $\partial_{e_j,\star}$, written without a square root. This is
  also why MW's operator does not depend on the choice of the square root.
- `torusOperator e U` is $\partial_U$ for $U\in\mathrm{Sym}(\mathfrak h)$:
  $U$ is written as a polynomial in the $e_j$ through
  `SymmetricAlgebra.equivMvPolynomial e`, and $e_j$ acts by
  $\partial_{e_j}$.
- `starOperator e D S` is $\partial_{S,\star}$ for
  $S\in\mathrm{Sym}(\mathfrak h)$, the same polynomial in the operators
  $\partial_{e_j,\star}$. Since $\partial_{S,\star}=D^{1/2}\circ\partial_S
  \circ D^{-1/2}$ is multiplicative in $S$, this is MW's
  $\partial_{S,\star}$ with $D=D_\star$.
- `twistedRational σ₀ τ m c X` is
  $\bigl(\sum_\mu c_\mu\exp\mu(X)\bigr)/D_\star(\sigma_X)^m$ for
  $X\in\mathfrak h$ and finitely many coefficients $c_\mu$ indexed by linear
  forms $\mu$. When the $\mu$ lie in the root lattice and vanish on
  $(1-\sigma_0)\mathfrak h$, the numerator is a Laurent polynomial on
  $T'$, and this is a regular rational function on
  $\widetilde T'_{\widetilde G\text{-reg}}(\mathbb C)$, read at
  $\exp(X)\gamma_0$.
- `positiveRoots H X₀` is the set of roots $\chi$ with
  $\operatorname{Re}\chi(X_0)>0$; for a real-regular $X_0$
  (`IsRealRegular`) these are the positive roots of a positive system, and
  every positive system arises in this way.
- `D.arthurOperator ν Y B σ₀ τ e a φ v` is Arthur's operator applied to
  $\varphi$ at $v$, by MW's formula IX.1.6 (1): if $a(v)$ is the expansion
  of $z$ for $\Gamma_{\sigma_X}$ in the bases $Y$ of $\mathrm{Sym}(\mathfrak
  q)$ and $B$ of $\mathrm{Sym}(\mathfrak h)$, then
  $(\delta\varphi)(v)=\sum_{k,l}c^{\widetilde G}_{\widetilde M}(Y_k)\,
  a_{k,l}(v)\,(\partial_{B_l,\star}\varphi)(v)$. The coefficients are
  frozen at $v$: this is `starOperator` of the symbol
  `D.arthurSymbol ν Y B (a v)` evaluated at $v$, and the constants
  $c^{\widetilde G}_{\widetilde M}$ are evaluated at a point $\nu$ where
  every $\theta_P(\nu)$ is nonzero.

## The statements

`StarOperatorStatement` (MW IX.1.4, Lemma): let $\mathfrak g$ be a
finite-dimensional complex Lie algebra with split Cartan subalgebra
$\mathfrak h$, $\sigma_0$ a Lie automorphism normalizing $\mathfrak h$,
$\tau(X)$ the adjoint action of $\exp X$, and $e$ a basis of $\mathfrak h$.
For every real-regular $X_0$, every basis $B$ of $\mathrm{Sym}(\mathfrak h)$
and every $S\in\mathrm{Sym}(\mathfrak h)$ there are finitely many indices
$u$ and complex polynomials $p_u$ in variables indexed by the roots positive
at $X_0$ such that, for every function $\varphi$ smooth on the regular set
and every regular $v$,
\[
 (\partial_{S,\star}\varphi)(v)=\sum_up_u\bigl(((1-(\chi)(\sigma_X))^{-1})_\chi
 \bigr)\,(\partial_{B_u}\varphi)(v),\qquad X=\textstyle\sum_iv_ie_i .
\]

`ArthurOperatorStatement` (MW IX.1.3, Proposition): with $\mathfrak g$,
$\mathfrak h$, $\sigma_0$, $\tau$, $e$ as above, let $D$ be Levi data
(`RealLeviDatum`) with $d\ge1$ (`1 ≤ D.codim`, that is
$\widetilde M\ne\widetilde G$), $\nu$ a point at which every
$\theta_P(\nu)$ is nonzero, $z$ in the center of $U(\mathfrak g)$, $Y$ a
basis of the symmetric tensors on $\mathfrak q$ and $B$ a basis of
$\mathrm{Sym}(\mathfrak h)$, and let $a(v)$ be an expansion of $z$ for
$\Gamma_{\sigma_X}$ at every regular $v$. Then there are finitely many
indices $u$, functions $q_u$, exponents $m_u$ and finitely supported
coefficients $P_u$ such that

- $\delta^{\widetilde G}_{\widetilde M}(z)\varphi=\sum_uq_u\,
  \partial_{B_u}\varphi$ at every regular $v$, for every $\varphi$ smooth
  on the regular set;
- (i) $q_u(v)$ = `twistedRational σ₀ τ (m u) (P u)` at $X=\sum_iv_ie_i$ for
  every regular $v$, where every $\mu$ in the support of $P_u$ lies in the
  root lattice (`AddSubgroup.closure (cartanRoots H)`) and vanishes on
  $(1-\sigma_0)\mathfrak h$: $q_u$ is the restriction of a regular rational
  function on $\widetilde T'_{\widetilde G\text{-reg}}(\mathbb C)$;
- (ii) for every real-regular $X_0$, every $X\in\mathfrak h$ and every
  sequence $Y_j$ of $\sigma_0$-fixed vectors of $\mathfrak h$ with
  $\operatorname{Re}\chi(Y_j)\to\infty$ for every root $\chi$ positive at
  $X_0$ and $\sigma_{X+Y_j}$ regular for all $j$, the rational function of
  (i) tends to $0$ along $X+Y_j$.

`OperatorCoefficientsStatement` is the conjunction of the two statements.

## Relation to MW's formulation

- **Bases.** MW expand in a basis $\mathcal B$ of the coinvariants
  $\mathrm{Sym}(\mathfrak t)_{\theta,\omega}$, acting on $\omega$-invariant
  functions; the statements here expand in a basis of
  $\mathrm{Sym}(\mathfrak h)$ and hold for all smooth functions on the
  regular set. This is stronger: on $\omega$-invariant functions
  $\partial_{B_u}=\partial_{\bar B_u}$ with $\bar B_u$ the image of $B_u$ in
  the coinvariants, and writing each $\bar B_u$ in $\mathcal B$ expresses
  MW's coefficients $b(U;S)$ and $q^{\widetilde G}_{\widetilde M}(U;z)$ as
  constant linear combinations of the $p_u$ and $q_u$ here, which keeps
  every property stated.
- **Positive roots.** MW's Lemma uses one representative $\alpha>0$ in each
  $\theta$-orbit; `StarOperatorStatement` allows polynomials in the values
  at all roots positive at $X_0$. The value $(\chi)(\sigma)$ is constant on
  $\sigma$-orbits, so for a $\sigma_0$-stable positive system the two forms
  agree. The statement is made for every positive system: since
  $(-\chi)(\sigma)=(\chi)(\sigma)^{-1}$ ($\sigma$ preserves the pairing of
  $\mathfrak g_\chi$ with $\mathfrak g_{-\chi}$), one has
  $(1-(-\chi)(\sigma))^{-1}=1-(1-(\chi)(\sigma))^{-1}$, so a polynomial in
  the values at any roots is one in the values at the positive roots.
- **The limit (ii).** MW let $t'_k$ run through $T'(\mathbb C)$ with
  $|\alpha_{T'}(t'_k)|\to\infty$ for the simple roots $\alpha$ of a
  $\theta$-stable base. By (i) the function is invariant under translation
  of $X$ by $(1-\sigma_0)\mathfrak h$, and when $\sigma_0$ has finite order
  on $\mathfrak h$ (as $\theta$ has on $\mathfrak t$), $\mathfrak h=
  \mathfrak h^{\sigma_0}\oplus(1-\sigma_0)\mathfrak h$; so MW's sequences
  may be taken of the form $\exp(Y_j)$ with $Y_j$ fixed by $\sigma_0$, as
  MW do in the proof (p. 994, with $t_j\in T^{\theta,0}(\mathbb C)$). For
  such $Y_j$, $N_\alpha(Y_j)=n_\alpha\alpha(Y_j)$ and
  $|\exp N_\alpha(Y_j)|=\exp(n_\alpha\operatorname{Re}\alpha(Y_j))$, and
  divergence along the simple roots is divergence along all positive roots.
  So (ii) is MW's (ii) for $\theta$-stable bases. For a positive system that
  $\sigma_0$ does not preserve, no $\sigma_0$-fixed sequence satisfies the
  hypothesis (a positive $\chi$ with $\chi\circ\sigma_0^{-1}$ negative would
  need $\operatorname{Re}\chi(Y_j)\to+\infty$ and $-\infty$), and (ii) says
  nothing.
- **The point $\gamma'$.** MW's limit is for every
  $\gamma'\in\widetilde T'(\mathbb C)$; here $X$ runs through all of
  $\mathfrak h$, and $\exp(X)\gamma_0$ runs through all of
  $\widetilde T(\mathbb C)$.

## Scope

The operators $\delta^{\widetilde G}_{\widetilde M}(z)$ are given here by
Arthur's formula IX.1.6 (1), in terms of Harish-Chandra's expansion and the
constants $c^{\widetilde G}_{\widetilde M}$. Their characterization in
IX.1.2 (1), an identity between weighted orbital integrals of $zf$ and of
$f$, is not stated in this file: it needs the invariant weighted orbital
integrals $I^{\widetilde G}_{\widetilde M}$ and the action of the center
of $U(\mathfrak g)$ on test functions on $\widetilde G(\mathbb R)$, which
this file does not use. The two statements are statements about
differential operators with explicit coefficients on an open set of
$\mathbb R^n$ and about Lie-algebraic data; nothing in them depends on the
group $\widetilde G(\mathbb R)$ beyond its complexified Lie algebra, the
automorphism $\sigma_0$ and the torus action $\tau$.

## Why they hold

`StarOperatorStatement` follows MW's proof of the Lemma (pp. 987–988). Group
the roots in $\sigma_0$-orbits $O$; then $D_\star(\sigma_X)=\prod_O
(1-(O)(\sigma_X))$ with $(O)(\sigma_X)=\epsilon_O\exp N_O(X)$, so
$\partial_{e_j}(O)=-N_O(e_j)(O)$ and
\[
 \partial_{e_j,\star}=\partial_{e_j}+\tfrac12\sum_ON_O(e_j)\bigl(1-(1-(O))^{-1}
 \bigr),
\]
an operator of the stated form (this is MW (3) before the grouping into
$\alpha$ and $-\alpha$). By MW (2),
$\partial_{e_j}(1-(O))^{-m}=m N_O(e_j)\bigl((1-(O))^{-m}-(1-(O))^{-m-1}\bigr)$,
so $\partial_{e_j}$ preserves the polynomials in the $(1-(O))^{-1}$, and
induction on the degree of $S$, for monomials in the basis $e$, gives
$\partial_{S,\star}$ as a polynomial combination of the $\partial_U$ with
$U$ monomials in $e$; writing these in the basis $B$ and replacing negative
roots by positive ones as above gives the statement.

`ArthurOperatorStatement` follows MW IX.1.6 (pp. 993–994). By the
definition, $\delta^{\widetilde G}_{\widetilde M}(z)=\sum_l\bigl(\sum_k
c^{\widetilde G}_{\widetilde M}(Y_k)a_{k,l}\bigr)\partial_{B_l,\star}$, and by
`StarOperatorStatement` $\partial_{B_l,\star}=\sum_ub(U_u;B_l)\partial_{B_u}$,
so
\[
 q_u=\sum_{k,l}c^{\widetilde G}_{\widetilde M}(Y_k)\,a_{k,l}(\cdot,z)\,
 b(B_u;B_l),
\]
MW's formula (2).

- (i): by IX.1.5 Lemma (i)
  (`HarishChandraCoefficientsRationalStatement`), $D_\star^{\,n}a_{k,l}$ is a
  finite sum of exponentials $\exp\mu(X)$ with $\mu$ in the root lattice; the
  $b(B_u;B_l)$ are polynomials in the $(1-(\chi)(\sigma_X))^{-1}$, and
  $(1-(\chi)(\sigma_X))^{-1}$ is the product of the other factors of the
  orbit product, divided by $D_\star$. The projection $\mu_P$ is equivariant
  for the adjoint action of $\mathfrak h$, so $c^{\widetilde
  G}_{\widetilde M}$ vanishes on vectors of nonzero weight; since $z$ is
  invariant under the torus, the combination $\sum_kc(Y_k)a_{k,l}$ does not
  change when $\sigma_X$ is conjugated by $\exp W$, $W\in\mathfrak h$, which
  replaces $X$ by $X+(1-\sigma_0)W$. A sum of exponentials invariant under
  these translations involves only $\mu$ vanishing on
  $(1-\sigma_0)\mathfrak h$.
- (ii): the symbol $\sum_{k,l}c^{\widetilde G}_{\widetilde M}(Y_k)a_{k,l}B_l$
  is $c^{\widetilde G}_{\widetilde M}\otimes\mathrm{id}$ applied to the
  tensor $\Gamma_{\sigma_X}^{-1}(z)$, so it does not depend on the basis $Y$,
  which may be taken with one vector equal to $1$ and the others of constant
  term zero (`IsUnitNormalized`). The summand with $Y_k=1$ vanishes, since
  $\mu_P(1)=1$ has no component of degree $d\ge1$, so
  $c^{\widetilde G}_{\widetilde M}(1)=0$. For the other $k$, IX.1.5
  Lemma (ii) (`HarishChandraCoefficientsLimitStatement`, applied to the
  $\sigma_X$-fixed vectors $Y_j$; $\sigma_X$ acts on $\mathfrak h$ as
  $\sigma_0$ does) gives $a_{k,l}(\sigma_{X+Y_j},z)\to0$. Each
  $(1-(\chi)(\sigma_{X+Y_j}))^{-1}$ with $\chi$ positive tends to $0$,
  because $|(\chi)(\sigma_{X+Y_j})|=|(\chi)(\sigma_X)|\exp(n_\chi
  \operatorname{Re}\chi(Y_j))\to\infty$; so the $b(B_u;B_l)$ converge, and
  $q_u\to0$.
