# Schwartz property and rationality of an orbital class given by a recursion

The module `Langlands.Stabilization.Local.Schwartz.Rationality` states
assertions (1) and (2) of VIII.1.8 ("Une propriété d'annulation") in the
non-archimedean chapter of Mœglin and Waldspurger's stabilisation of the
twisted trace formula. For a Levi space $\widetilde M$ of $\widetilde G$ and
$f\in I(\widetilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$, these assertions say:

1. the almost compact class ${}^c\theta^{\widetilde G}_{\widetilde M}(f)$ is a
   Schwartz function (VIII.1.7);
2. for every tempered $\omega$-representation $\tilde\pi$ of
   $\widetilde M(F)$, the function
   $\tilde\lambda\mapsto I^{\widetilde M}(\tilde\pi,\tilde\lambda,{}^c\theta^{\widetilde G}_{\widetilde M}(f))$
   on $i\widetilde{\mathcal A}^*_{\widetilde M}/i\widetilde{\mathcal A}^\vee_{\widetilde M,F}$
   is the restriction of a rational function on
   $\widetilde{\mathcal A}^*_{\widetilde M,\mathbb C}/i\widetilde{\mathcal A}^\vee_{\widetilde M,F}$
   with finitely many polar hyperplanes, of equations
   $e^{\langle\lambda,\check\alpha\rangle}=c$ for roots
   $\alpha\in\Sigma(A_{\widetilde M})$.

Their proof in the source is an induction over the Levi spaces. The
definition VIII.1.5 (1) of ${}^c\theta$ gives the recursion

$${}^c\theta^{\widetilde G}_{\widetilde M}(f)=\phi^{\widetilde G}_{\widetilde M}(f)-
\sum_{\widetilde L\in\mathcal L(\widetilde M),\,\widetilde L\neq\widetilde G}
{}^c\theta^{\widetilde L}_{\widetilde M}\bigl({}^c\phi^{\widetilde G}_{\widetilde L}(f)\bigr),$$

and by induction the terms with $\widetilde L\neq\widetilde G$ satisfy (1) and
(2). For $\phi^{\widetilde G}_{\widetilde M}(f)$, the coefficients
$X\mapsto I^{\widetilde M}(\tilde\pi,X,\phi^{\widetilde G}_{\widetilde M}(f))$
are the Fourier coefficients of the weighted character
$\tilde\lambda\mapsto J^{\widetilde G}_{\widetilde M}(\tilde\pi_{\tilde\lambda},f)$
on the imaginary torus. That function is smooth and extends to a rational
function with poles of the stated form. So (1) and (2) hold for it, and they
pass to differences and finite sums.

The module states this argument. The recursion, the facts on the weighted
character and the induction hypothesis are hypotheses; the module does not
construct ${}^c\theta$, $\phi$ or the weighted characters. It states the
assertions and proves neither.

## Sources

- C. Mœglin, J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2, Progress in Mathematics 317 (2016):
  - VIII.1.8, printed p. 952 (PDF p. 392): assertions (1) and (2) and their
    proof; the recursion is the definition VIII.1.5 (1), used again in the
    proof of the Proposition on printed p. 953;
  - VIII.1.7, printed pp. 950–952 (PDF pp. 390–392): the coefficients
    $I^{\widetilde M}(\tilde\pi,X,\phi)$, Schwartz functions, and the function
    $\tilde\lambda\mapsto I^{\widetilde M}(\tilde\pi,\tilde\lambda,\phi)$ given by
    the series (4);
  - VIII.1.2, printed pp. 936–938 (PDF pp. 376–378): rational functions on
    the complex torus in exponential coordinates, the meaning of (2), and the
    section $\tilde\lambda(X_0)=0$.

## Setting and notation

As in `Langlands.Stabilization.Local.Schwartz.Coefficient`, heights in
$\widetilde M$ are measured from a base point $X_0$ of
$\widetilde{\mathcal A}_{\widetilde M,F}$. The heights then form a lattice
`Λ` in the real vector space `V` $=\mathcal A_{\widetilde M}$, with
`FullLattice Λ`. The complex torus is `Torus Λ` and the compact torus
`RealTorus Λ`, with a Haar probability measure `σ`. The map `contour 0`
(from `Langlands.Stabilization.Local.ShiftedCoefficient`) sends $\mu$ to the
point $i\mu$ of the complex torus. The roots enter through a family
`coroot : κ → V` of coroots $\check\alpha$.

The almost compact test classes of $\widetilde M$ are `O.almost.Q` for an
orbital chart `O : OrbitalChart D ι` over the height chart `D` of $M$ (module
`Langlands.Stabilization.Local.OrbitalExtension`). A tempered character is a
linear form `T : O.compact.Q →ₗ[ℂ] ℂ` on compact classes, and a family of them
is a set `𝒯`. From `Coefficient`: `classCoefficient O T q X` is the coefficient
$I^{\widetilde M}(\tilde\pi,X,q)$, `IsSchwartzClass O 𝒯 q` says that these
coefficients decrease rapidly for every `T ∈ 𝒯` (VIII.1.7 (3)), and
`classSpectralFunction O T q` is the series (4),
$\mu\mapsto\sum_X e^{i\langle\mu,X\rangle}I^{\widetilde M}(\tilde\pi,X,q)$.

The module defines:

- `imaginaryRestriction F μ = F (contour 0 μ)`, the restriction of a function
  on the complex torus to the imaginary torus;
- `IsCorootRational coroot F`: there is a list `L` of pairs $(x,c)$ with
  `OnCorootRays coroot L` (each $x$ is a nonzero lattice point on a ray
  $\mathbb R_{>0}\check\alpha$) and a function $g$ in `regular Λ` such that
  $F(z)\prod_{(x,c)\in L}(e^{\langle z,x\rangle}-c)=g(z)$ wherever the product,
  `denominator L z`, is nonzero. This is the rationality of (2), with the
  polar hyperplanes $e^{\langle\lambda,x\rangle}=c$ taken on lattice points of
  the coroot rays, as in `HasCorootPolesAt` of
  `Langlands.Stabilization.Local.AffineRational`. When `V` is a submodule `a`,
  the condition after `OnCorootRays` is `HasPolesIn L F` of
  `Langlands.Stabilization.Local.Schwartz.Vanishing`;
- `IsWeightedFourier σ coroot c`: there is a coroot-rational `F` whose
  restriction to the imaginary torus is smooth (`TorusSmooth`) and has the
  Fourier coefficients `c` (`torusCoefficient`). For
  $c(X)=I^{\widetilde M}(\tilde\pi,X,\phi^{\widetilde G}_{\widetilde M}(f))$ and
  $F(\tilde\lambda)=J^{\widetilde G}_{\widetilde M}(\tilde\pi_{\tilde\lambda},f)$,
  this is the input of the proof in the source;
- `HasRationalSpectrum O coroot T q`: `classSpectralFunction O T q` is the
  restriction to the imaginary torus of a coroot-rational function. This is
  assertion (2) for the character `T`.

## Statements

`RationalityStepStatement`. Let `Λ` be a full lattice and `σ` a Haar
probability measure on `RealTorus Λ`. Let `O` be an orbital chart, `coroot` a
family of coroots, `T` a linear form on `O.compact.Q`, `p` an almost compact
class, and `q : Fin n → O.almost.Q`. Suppose that
`IsWeightedFourier σ coroot (classCoefficient O T p)` holds, and that for
every `j` the coefficients `classCoefficient O T (q j)` decrease rapidly and
`HasRationalSpectrum O coroot T (q j)` holds. Then the same two properties hold
for `p - ∑ j, q j`.

`RecursionRationalityStatement`. Keep `Λ`, `σ`, `O` and `coroot`, and let `𝒯`
be a set of linear forms on `O.compact.Q`. Let `C` be a height chart of a
totally disconnected locally compact group $G$, `U : C.ac →ₗ[ℂ] O.almost.Q`,
`Φ : SchwartzBruhat G → O.almost.Q` and
`R : Fin n → SchwartzBruhat G → O.almost.Q`. Suppose:

- the recursion `U (C.includeTest f) = Φ f - ∑ j, R j f` for every compactly
  supported test `f`;
- `IsWeightedFourier σ coroot (classCoefficient O T (Φ f))` for every `f` and
  every `T ∈ 𝒯`;
- for every `f` and `j`, `IsSchwartzClass O 𝒯 (R j f)` and
  `HasRationalSpectrum O coroot T (R j f)` for every `T ∈ 𝒯`.

Then for every compactly supported test `f`,
`IsSchwartzClass O 𝒯 (U (C.includeTest f))` (assertion (1)) and
`HasRationalSpectrum O coroot T (U (C.includeTest f))` for every `T ∈ 𝒯`
(assertion (2)).

`RationalityStatement` is the conjunction of the two.

## Relation to the source

To obtain (1) and (2) of VIII.1.8, take for `U` the map
${}^c\theta^{\widetilde G}_{\widetilde M}$ on almost compact tests of
$\widetilde G$ (the extension in `OrbitalExtensionStatement` of
`Langlands.Stabilization.Local.OrbitalExtension`). Take
`Φ f` $=\phi^{\widetilde G}_{\widetilde M}(f)$, and let `R` run over the terms
${}^c\theta^{\widetilde L}_{\widetilde M}({}^c\phi^{\widetilde G}_{\widetilde L}(f))$
for the finitely many $\widetilde L\in\mathcal L(\widetilde M)$ with
$\widetilde L\neq\widetilde G$. The hypothesis on `R` is the conclusion of the
same statement for $\widetilde L$, applied to the compact input
${}^c\phi^{\widetilde G}_{\widetilde L}(f)$. Induction over the Levi spaces then
gives (1) and (2) for every $\widetilde G$.

Differences from the source:

- The family `𝒯` of tempered characters is a parameter; the source takes all
  tempered $\omega$-representations of $\widetilde M(F)$. Characters are
  linear forms on compact orbital classes, as in `Coefficient`.
- The conclusion is stated for compact input `C.includeTest f`. In the source
  $f$ lies in $I(\widetilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$ and is lifted
  to a compactly supported test; an arbitrary almost compact test need not be
  Schwartz.
- Coefficients are indexed by `Λ`, that is by $X-X_0$, and the rational
  function lives on `Torus Λ` with the section $\tilde\lambda(X_0)=0$ of
  VIII.1.2.
- `IsCorootRational` constrains `F` only off the zeros of its denominator.
  `HasRationalSpectrum` asks for equality with `F` at every point of the
  imaginary torus, polar points included.

## Expected proof

For `RationalityStepStatement`, write $c_p$ and $c_j$ for the coefficients of
`p` and `q j`. Then `classCoefficient O T (p - ∑ j, q j) = c_p - ∑ j, c_j`,
because `T` and `O.component X` are linear. By the second clause of
`FourierSeriesStatement`, $c_p$ decreases rapidly and
`series c_p = imaginaryRestriction F_p`. Rapid decrease passes to differences
and finite sums. By the first clause, each series converges absolutely, so the
series of the combination is the same combination of series. The function
$F=F_p-\sum_jF_j$ is coroot-rational, with the concatenated list $L$: its
denominator is the product of the denominators, and
$F\cdot d=g_p\prod_kd_k-\sum_jg_jd_p\prod_{k\neq j}d_k$ off the zeros of $d$.
Denominators lie in `regular Λ`, a subalgebra that contains the monomials.
`RecursionRationalityStatement` follows by applying the step to
`p = Φ f`, `q = fun j => R j f` and each `T ∈ 𝒯`.
