# Uniform bounds on tubes for products of $\Gamma_1$

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.5.4, printed p. 1070 (PDF p. 510), define the space $U_{\tilde M}^{\tilde G}$
after (4) and give its holomorphy and boundedness properties in (5).
`GammaOneTubeStatement` treats finite linear combinations of the products in
that description under an explicit open tube hypothesis.

## Parameters and products

Let $V$ be a complex normed space, $W$ a finite-dimensional real normed space
and $p:V\to W$ a continuous real-linear map. For each $i$ in a finite index
set $A$, take a nonzero continuous complex-linear functional $\ell_i$ on $V$,
a continuous real-linear functional $b_i$ on $W$, and $c_i\in\mathbb C$ such that
\[
  \operatorname{Re}(\ell_i(z)+c_i)=b_i(p(z)).
\]
In particular $c_i$ is imaginary, by evaluation at zero. In the source,
$V=\mathcal A_{\tilde M,\mathbb C}^*$, $W=\mathcal A_{\tilde M}^*$, $p$ takes real
parts, and $\ell_i$ and $b_i$ evaluate on a restricted coroot. The hypotheses
keep the linear algebra needed for the estimate.

`gammaOneSpan ℓ c A` is the complex span of the functions
\[
  z\longmapsto\prod_{i\in S}\Gamma_1(\ell_i(z)+c_i),\qquad S\subseteq A,
\]
using `gammaOneReg` from `GammaOne`. For a finite linear combination as in IX.5.4,
index all occurrences in all its products separately. Each product is then a
subset product, including when forms or shifts repeat. This larger span also
allows the empty product and arbitrary subsets, without an independence or
lattice condition. It does not identify the indexing classes of (4).

`gammaOneRegular ℓ c A z` means that every shifted argument avoids all nonzero
integers. Only there do we use the values of the displayed products to specify
the meromorphic sum. The total Lean values at poles of individual factors need
not give the value after cancellation.

## Estimate

Every $f$ in this span is analytic at each point of $p^{-1}(0)$. Let $U\subseteq W$
be open. Suppose $g$ is analytic throughout $p^{-1}(U)$ and agrees with $f$ at
every regular point there. For each compact $K\subseteq U$ and each $n\ge 0$,
there is a uniform bound on
\[
  \|D^n g(z)\|,\qquad p(z)\in K,
\]
where `iteratedFDeriv ℂ n g` uses the operator norm of the multilinear derivative.
For $n=0$ this bounds the function itself. Individual factors may have poles in
the tube. The hypothesis on $g$ accounts for cancellations in the sum.

Formula (5) assumes absence of poles over the specified compact set. Here the
representative is required on a tube over an open neighborhood of that compact
set. This statement does not deduce the existence of such a tube from pointwise
holomorphy over the compact set. The extra room allows one to apply Cauchy
estimates with a radius independent of the imaginary part of the parameter.
