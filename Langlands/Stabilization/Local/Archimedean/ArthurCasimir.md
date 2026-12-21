# Arthur's differential operator of the Casimir element

## Sources

- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, identifier `moeglin-waldspurger-2016-twisted-stabilization-2`,
  SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`:
  - IX.1.4, printed pp. 986–987 (PDF pp. 426–427): the orbit $(\alpha)$ of a
    root $\alpha$ under $\theta$, its length $n_\alpha$, and
    $(\alpha)(\gamma)=\epsilon_\alpha\prod_{m<n_\alpha}\theta^m(\alpha)(t_\gamma)$,
    the scalar by which $(\mathrm{ad}\,\gamma)^{n_\alpha}$ acts on
    $\mathfrak g_\alpha$.
  - IX.1.6 (1), printed p. 993 (PDF p. 433): for $z\in Z(G)$ and
    $\gamma\in\widetilde T_{\widetilde G\text{-reg}}(\mathbb R)$,
    \[
     \delta^{\widetilde G}_{\widetilde M}(\gamma,z)=\sum_{k\ge1,\,l\ge0}
     c^{\widetilde G}_{\widetilde M}(Y_k)\,a_{k,l}(\gamma,z)\,
     \partial_{H_l,\star}(\gamma),
    \]
    where $z=\sum_{k,l}a_{k,l}(\gamma,z)\,\Gamma_\gamma(Y_k\otimes H_l)$ in
    bases $(Y_k)$ of $\mathrm{Sym}(\mathfrak q)$ with $Y_0=1$ and $(H_l)$ of
    $\mathrm{Sym}(\mathfrak t)$.
  - IX.1.7, printed pp. 994–997 (PDF pp. 434–437): the invariant form
    $(\cdot,\cdot)$ on $\mathfrak g$ and the Casimir element $\Omega$
    (pp. 994–995); for $d=a_{\widetilde M}-a_{\widetilde G}\ge1$ the function
    $C^{\widetilde G}_{\widetilde M}=0$ if $d\ge2$ and, if $d=1$,
    \[
     C^{\widetilde G}_{\widetilde M}(\gamma)=-\sum_{\alpha\in
     \Sigma_G(T)^\theta-\Sigma_M(T)^\theta}|(N_\alpha)_{|\mathcal
     A_{\widetilde M}}|\,n_\alpha\,(1-(\alpha)(\gamma))^{-1}
     (1-(\alpha)(\gamma)^{-1})^{-1}
    \]
    (p. 995), with $\Sigma(T)^\theta$ a set of representatives of the orbits,
    $N_\alpha=\sum_{m<n_\alpha}\theta^m(\alpha)$ and
    $(N_\alpha)_{|\mathcal A_{\widetilde M}}$ its orthogonal projection to
    $\mathcal A_{\widetilde M}\subseteq\mathfrak t$; Proposition (p. 995):
    for $d\ge1$ and every $\gamma\in\widetilde T_{\widetilde
    G\text{-reg}}(\mathbb R)$ the operator
    $\delta^{\widetilde G}_{\widetilde M}(\gamma,\Omega)$ is multiplication by
    $C^{\widetilde G}_{\widetilde M}(\gamma)$; proof pp. 995–997. Remark
    (p. 997): $\delta^{\widetilde G}_{\widetilde M}(\gamma,z)=0$ for
    $z\in\mathrm{Sym}(\mathfrak z(G))$ when $d\ge1$, so the Proposition holds
    for every element of $\Omega+\mathrm{Sym}(\mathfrak z(G))$.

The constants $c^{\widetilde G}_{\widetilde M}(Y)$ are `arthurConstant` of
`Langlands/Stabilization/Local/Archimedean/ArthurCoefficient.lean`, Harish-Chandra's
map $\Gamma_\gamma$ is `symmetricHarishChandraMap` of
`Langlands/Stabilization/Local/Archimedean/HarishChandraMap.lean`, expansions
are `IsHarishChandraExpansion` of
`Langlands/Stabilization/Local/Archimedean/HarishChandraCoefficients.lean`, and
the Casimir element of a nondegenerate form is
`Langlands.Algebra.LieCasimir.casimir` (`Langlands/Algebra/LieCasimir.lean`).

## Definitions

- `rootTensorEnveloping H : TensorAlgebra ℂ 𝔮 →ₐ[ℂ] U(𝔤)` is the product
  map, the lift of the inclusion $\mathfrak q\subseteq\mathfrak g\to U(\mathfrak
  g)$, where $\mathfrak q$ (`rootSubmodule H`) is the sum of the root spaces.
  On the symmetric tensors (`symmetricTensors`, the span of the powers
  $x^{\otimes n}$) it is the symmetrization
  $\mathrm{Sym}(\mathfrak q)\to U(\mathfrak g)$, which is how the elements
  $Y_k$ of $\mathrm{Sym}(\mathfrak q)$ enter $c^{\widetilde G}_{\widetilde
  M}(Y_k)$.
- `twistOrbitLength H σ χ` is $n_\chi$, the least $n\ge1$ with
  $\sigma^n(\mathfrak g_\chi)=\mathfrak g_\chi$ (and $0$ if there is none).
  For $\sigma=\mathrm{ad}\,\gamma$ the automorphism $\sigma$ maps
  $\mathfrak g_\alpha$ onto $\mathfrak g_{\theta\alpha}$, so this is MW's
  $n_\alpha$.
- `twistRootValue H σ χ` is the scalar by which $\sigma^{n_\chi}$ acts on
  the root space $\mathfrak g_\chi$ (a line, which $\sigma^{n_\chi}$
  preserves); for $\sigma=\mathrm{ad}\,\gamma$ this is MW's
  $(\alpha)(\gamma)$. If no such scalar exists the value is $0$; for roots
  it always exists.
- `D.arthurSymbol ν Y B a` is $\sum_{k,l}a(k,l)\,c^{\widetilde
  G}_{\widetilde M}(Y_k)\,B_l\in\mathrm{Sym}(\mathfrak h)$, with
  $c^{\widetilde G}_{\widetilde M}$ evaluated at the point $\nu$ through
  `D.arthurConstant ν`. When $a$ is the expansion of $z$ for $\Gamma_\sigma$,
  this is the right-hand side of MW IX.1.6 (1) with each
  $\partial_{H_l,\star}(\gamma)$ replaced by $H_l$; the sum includes $k$
  with $Y_k$ of degree $0$, which contributes nothing when $d\ge1$ because
  $\mu_P(1)=1$ has no component of degree $d$.
- `D.casimirConstant σ X` is $0$ unless $d=1$ (`D.codim = 1`), and for $d=1$
  it is
  \[
   -\sum_{\chi}n_\chi\,|\chi(\iota X)|\,(1-(\chi)(\sigma))^{-1}
   (1-(\chi)(\sigma)^{-1})^{-1},
  \]
  the sum over the roots $\chi$ of $\mathfrak h$ (`cartanRoots H`) that do
  not vanish on $\iota(\mathfrak a)$, where $X$ is a vector of
  $\mathfrak a=\mathfrak a_{\widetilde M}$ of length $1$ orthogonal to
  $\mathfrak a_{\widetilde G}$ (`centralSpace D.R`).

This is MW's $C^{\widetilde G}_{\widetilde M}(\gamma)$ for $\sigma=\mathrm{ad}\,
\gamma$: since $\gamma\in\widetilde M$, the automorphism $\sigma$ fixes
$\mathcal A_{\widetilde M}$ pointwise, so $\langle N_\alpha,X\rangle=n_\alpha
\alpha(X)$; the roots vanish on $\mathcal A_{\widetilde G}$, so for $d=1$ the
projection of $N_\alpha$ to $\mathcal A_{\widetilde M}$ lies on the line
$\mathbb R X$ and has length $|\langle N_\alpha,X\rangle|=n_\alpha|\alpha(X)|$.
The value of $\chi(\iota X)$ is real by `root_restrict`, and replacing $X$ by
$-X$ does not change the sum. The summand is constant on the
$\sigma$-orbit of $\chi$, so the sum over all roots equals MW's sum over orbit
representatives weighted by $n_\alpha$.

## The statement

`ArthurCasimirStatement`: let $\mathfrak g$ be a finite-dimensional complex
Lie algebra with split Cartan subalgebra $\mathfrak h$, and `D` Levi data
(`RealLeviDatum`) with $d\ge1$ (`1 ≤ D.codim`) whose invariant form `D.B` is
symmetric and nondegenerate; let $\Omega$ be its Casimir element. Let
$\sigma$ be a Lie automorphism of $\mathfrak g$ that is a regular twist of
$\mathfrak h$ (`IsRegularTwist`), preserves `D.B` and fixes
$\iota(\mathfrak a)$ pointwise. Let $\nu$ be a complex linear form on
$A=\mathfrak a_{\widetilde M}\otimes\mathbb C$ at which every $\theta_P$ is
nonzero, and $X\in\mathfrak a$ a unit vector orthogonal to
$\mathfrak a_{\widetilde G}$. Let $w$ lie in the subalgebra of
$U(\mathfrak g)$ generated by the center of $\mathfrak g$ (MW's
$\mathrm{Sym}(\mathfrak z(G))$). Then for all bases $Y$ of the symmetric
tensors on $\mathfrak q$ and $B$ of $\mathrm{Sym}(\mathfrak h)$, and every
expansion $a$ of $z=\Omega+w$ for $\Gamma_\sigma$,
\[
 \sum_{k,l}a(k,l)\,c^{\widetilde G}_{\widetilde M}(Y_k)\,B_l
 =C^{\widetilde G}_{\widetilde M}(\sigma)\cdot1
 \quad\text{in }\mathrm{Sym}(\mathfrak h).
\]

Since $H\mapsto\partial_{H,\star}(\gamma)$ is linear and sends $1$ to the
identity, this identity of symbols gives MW's Proposition through
IX.1.6 (1). The regular element $\gamma$ of the twisted torus enters only
through $\sigma=\mathrm{ad}\,\gamma$; the statement covers every regular
twist with these properties, real or not.

## Why it holds

This follows MW's proof, pp. 995–997. Fix root vectors with
$B(E_\chi,E_{-\chi})=1$, transported along each $\sigma$-orbit by $\sigma$
(possible since $\sigma$ preserves $B$); then
$\Omega=\sum_jH_j^2+\sum_\chi E_\chi E_{-\chi}$ for a $B$-orthonormal basis
$(H_j)$ of $\mathfrak h$. For a root $\chi$ that does not vanish on
$\iota(\mathfrak a)$, the orbit of $-\chi$ differs from that of $\chi$
(the two take opposite values on $\iota(\mathfrak a)$, which $\sigma$ fixes).
In the $\sigma$-eigenvectors $E((\chi),\zeta)$ of
$\sum_m\mathfrak g_{\sigma^m\chi}$ the orbit contributes
$n_\chi^{-1}\sum_\zeta Y((\chi),\zeta)$, $Y=EE'+E'E$, and one computes
$\Gamma_\sigma(Y\otimes1)=(1-\lambda)(1-\lambda^{-1})Y+(\lambda-\lambda^{-1})
[E,E']$ with $[E,E']\in\mathfrak h$. Hence $\Omega$ is $\Gamma_\sigma$ of
$1\otimes U+\sum(1-\lambda)^{-1}(1-\lambda^{-1})^{-1}n_\chi^{-1}
Y((\chi),\zeta)\otimes1$, plus the contribution of the roots vanishing on
$\iota(\mathfrak a)$, which lies in $\Gamma_\sigma$ of
$\mathrm{Sym}(\mathfrak q_{\mathfrak m})\otimes\mathrm{Sym}(\mathfrak h)$.
Harish-Chandra's map is injective
(`Langlands.Stabilization.Local.Archimedean.HarishChandraMapStatement`), so
any expansion $a$ represents this tensor, and applying
$c^{\widetilde G}_{\widetilde M}\otimes\mathrm{id}$ computes the symbol:

- $c(1)=0$ since $d\ge1$; this also disposes of $w$, since the center of
  $\mathfrak g$ lies in $\mathfrak h$ and so $w=\Gamma_\sigma(1\otimes w')$;
- positive-degree symmetric tensors on the root spaces of $\mathfrak m$ map
  into $\mathfrak m_1U(\mathfrak g)$, since root vectors are $B$-orthogonal
  to $\mathfrak h$; so their $\mu_P$ vanish;
- for the other orbits, $\mu_P(Y((\chi),\zeta))$ is the projection to $A$
  of $-\xi N_\chi$ (with $\xi=\pm1$ the sign making $\xi\chi$ positive for
  $P$), homogeneous of degree $1$; so $c=0$ if $d\ge2$, and if $d=1$ the two
  chambers give $c(Y((\chi),\zeta))=-2n_\chi|\chi(\iota X)|$.

The identity
$n^{-1}\sum_{\zeta^n=1}(1-x\zeta)^{-1}(1-x^{-1}\zeta^{-1})^{-1}
=n(1-x^n)^{-1}(1-x^{-n})^{-1}$ and the symmetry between $\chi$ and $-\chi$
give $C^{\widetilde G}_{\widetilde M}(\sigma)$.

## Choices

- The symbol replaces the differential operators $\partial_{H_l,\star}(\gamma)$
  by the elements $H_l$ of $\mathrm{Sym}(\mathfrak h)$: the statement is the
  Lie-algebraic identity behind MW's Proposition, and does not involve
  functions on the torus.
- The form is assumed symmetric and nondegenerate, as MW's form is; MW's
  form is also positive definite on $X_*(T)\otimes\mathbb R$, which enters
  only through `B_real` on $\mathfrak a$.
- The length $|(N_\alpha)_{|\mathcal A_{\widetilde M}}|$ is written as
  $n_\chi|\chi(\iota X)|$ with a unit vector $X$ of $\mathfrak a$ orthogonal
  to $\mathfrak a_{\widetilde G}$, as in MW's proof (p. 996); the statement
  holds for each such $X$.
- The sum over all roots replaces MW's weighted sum over orbit
  representatives, as explained under Definitions.
