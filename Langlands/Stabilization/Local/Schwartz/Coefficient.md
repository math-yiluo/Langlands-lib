# Fourier coefficients of almost compact tests on height slices

The module `Langlands.Stabilization.Local.Schwartz.Coefficient` defines the
Fourier coefficients $I^{\widetilde G}(\tilde\pi,X,\phi)$ of an almost compact
test function along the height lattice, the Schwartz property, and the
function $\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi,\tilde\lambda,\phi)$
on the imaginary torus. These are the definitions of VIII.1.7 of Mœglin–
Waldspurger in the non-archimedean case. They are given twice: for test
functions, and for almost compact orbital classes, the elements of the
space $I_{ac}(\widetilde G(F),\omega)$ where MW's Schwartz functions live. The
module also states their relation with the twisted trace of the twisted
representations $\tilde\pi_{\tilde\lambda}$ for compactly supported tests,
formulas (1) and (2) of VIII.1.7. The main statement is
`CoefficientStatement`, the conjunction of `CompactCoefficientStatement` and
`ClassCoefficientStatement`. The module states it and does not prove it.

## Sources

- C. Mœglin, J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2, Progress in Mathematics 317 (2016), VIII.1.7 "Fonctions de
  Schwartz", printed pp. 950–952 (PDF pp. 390–392). The coefficients are
  defined by formula (1) for almost compact $\phi$, following [81] 6.4. The
  Schwartz property is the rapid decay of (3), and the smooth function is the
  series (4). The twisted representations $\tilde\pi_{\tilde\lambda}$ are those
  of VIII.1.3, printed p. 938 (PDF p. 378), and the section
  $\tilde\lambda(X_0)=0$ is the one at the end of VIII.1.2, printed pp. 937–938.

## Setting

The twisted space $\widetilde G(F)$ is presented through a chart, the
structure `HeightChart G Λ` of `Langlands.Stabilization.Local.AlmostCompact`.
Here $G$ stands for $G(F)$, a totally disconnected locally compact Hausdorff
group. Fix $\gamma_0\in\widetilde G(F)$ and $X_0\in\widetilde{\mathcal
A}_{\widetilde G,F}$. Then `D.linear` is the locally constant homomorphism
$H_{\widetilde G}:G(F)\to\Lambda=\mathcal A_{\widetilde G,F}$, `D.origin` is
$\widetilde H_{\widetilde G}(\gamma_0)-X_0$, and
$\texttt{D.height}\ g=\widetilde H_{\widetilde G}(g\gamma_0)-X_0$. A test
function on $\widetilde G(F)$ is a function of $g$ through
$g\mapsto g\gamma_0$. The space of almost compact tests is `D.ac`: functions
bi-invariant under one compact open subgroup whose restriction to every
height slice is compactly supported. `D.slice X φ` is $(1_X\circ\widetilde
H_{\widetilde G})\phi$, and `D.includeTest` embeds the compactly supported
tests.

An $\omega$-representation $\tilde\pi$ of $\widetilde G(F)$ is given by an
admissible representation $\rho$ of $G(F)$ on $W$ together with
$A=\tilde\pi(\gamma_0)$. Its twisted character, as a distribution, is
`twistedDistribution dg ρ hρ A`, the trace of $\rho(f)\circ A$
(`Langlands.BaseChange.TwistedCharacter.Basic`).

## Definitions

- `heightCoefficient D T φ X` $=T((1_X\circ\widetilde H)\phi)$. For $T$ the
  twisted character of $\tilde\pi$ this is MW's
  $I^{\widetilde G}(\tilde\pi,X+X_0,\phi)$, formula (1).
- `IsSchwartz D 𝒯 φ`: for every $T\in\mathcal T$ the height coefficients of
  $\phi$ are `RapidlyDecreasing` (from
  `Langlands.Stabilization.Local.Schwartz.FourierSeries`). MW's definition takes
  for $\mathcal T$ the twisted characters of all tempered
  $\omega$-representations of $\widetilde G(F)$. The family is a parameter
  here, so that the predicate does not depend on a Lean notion of temperedness.
- `spectralFunction D T φ` $=\sum_X e^{i\langle\mu,X\rangle}\,
  \texttt{heightCoefficient D T φ X}$ on the imaginary torus `RealTorus Λ`.
  This is MW's series (4), $\tilde\lambda=i\mu$ with $\tilde\lambda(X_0)=0$.
  Clause 1 of `FourierSeriesStatement` gives a smooth function with these
  Fourier coefficients when $\phi$ is Schwartz.
- `complexCharacter D l` for a complex linear form $l$ on $\mathcal
  A_{\widetilde G}$ is the character $g\mapsto e^{l(H_{\widetilde G}(g))}$ of
  $G(F)$. `complexTrace D dg ρ hρ A l` is the twisted character of
  $\tilde\pi_{\tilde\lambda}$, where $\tilde\lambda$ is the lift of $l$ with
  $\tilde\lambda(X_0)=0$. The representation is twisted by `complexCharacter D l`
  and the intertwiner becomes $e^{l(\text{origin})}A$, since
  $\tilde\pi_{\tilde\lambda}(g\gamma_0)=e^{\langle\tilde\lambda,\widetilde
  H(g\gamma_0)\rangle}\rho(g)A=e^{l(H(g))}\rho(g)\,e^{l(\text{origin})}A$. The
  twisted representation is admissible because the kernel of the character is
  open (`isAdmissible_twist_iff`).

### Orbital classes

An `OrbitalChart D ι` of `Langlands.Stabilization.Local.OrbitalExtension`
lists orbital forms on the chart. `O.compact.Q` is the quotient of the
compactly supported tests by the common kernel of these forms; for all
$\omega$-equivariant orbital integrals it is $I(\widetilde G(F),\omega)$.
`O.almost.Q` is the corresponding quotient of `D.ac`; for all orbital
integrals it is $I_{ac}(\widetilde G(F),\omega)$. `O.component X` maps the
class of $\phi$ to the class of $(1_X\circ\widetilde H)\phi$, and `O.ofCompact`
includes the compact classes. A twisted character is given by a locally
integrable function, so by the Weyl integration formula it vanishes on tests
whose regular semisimple orbital integrals all vanish. When the chart lists
these orbital integrals, the character is therefore a linear form on
`O.compact.Q`. The class-level definitions take such forms as parameters:

- `classCoefficient O T q X` $=T(\texttt{O.component X q})$, MW's
  $I^{\widetilde G}(\tilde\pi,X+X_0,\phi)$ for $\phi\in I_{ac}(\widetilde
  G(F),\omega)$;
- `IsSchwartzClass O 𝒯 q`: for every $T\in\mathcal T$ these coefficients are
  `RapidlyDecreasing`. This is MW's definition of a Schwartz function in
  $I_{ac}(\widetilde G(F),\omega)$, with the family of tempered characters as
  a parameter;
- `classSpectralFunction O T q`, the series (4) for these coefficients.

## Statement

`CompactCoefficientStatement`: for every chart `D`, Haar measure `dg`,
admissible $\rho$ with intertwiner $A$ (so $T$ is the twisted character of
$\tilde\pi$) and every compactly supported test $\phi$, with $c$ the height
coefficients of $\phi$:

1. only finitely many slices $(1_X\circ\widetilde H)\phi$ are nonzero;
2. for every complex linear form $l$, the twisted character of
   $\tilde\pi_{\tilde\lambda}$ at $\phi$ is the finite sum
   $\sum_X e^{l(X)}c(X)$. This is MW's formula (2), and it shows that
   $\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi_{\tilde\lambda},\phi)$ is a
   Laurent polynomial on the complex torus;
3. for every $\mu$ in the imaginary torus, the imaginary twist
   `imaginaryTrace` of `Langlands.Stabilization.Local.HeightCutoff` equals
   `spectralFunction D T (D.includeTest φ) μ`. So for compact tests the
   function (4) is $\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi_{\tilde\lambda},\phi)$
   on the imaginary torus;
4. $\phi$ is Schwartz for every family $\mathcal T$.

MW's formula (1) for compact tests says that the Fourier coefficient of
$\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi_{\tilde\lambda},\phi)$ at $X$
is $I^{\widetilde G}(\tilde\pi,(1_X\circ\widetilde H)\phi)$. The first clause of
`HeightCutoffStatement` states this. Clause 3 here is the inverse relation.

`ClassCoefficientStatement`: for every orbital chart `O`:

1. for a linear form $T$ on `O.compact.Q` and $\phi$ in `D.ac`, the height
   coefficients of the class of $\phi$ are the height coefficients of $\phi$
   for the distribution $T\circ\texttt{mkQ}$. So the class-level notions
   agree with those for tests;
2. for every compact class $c$, only finitely many components
   `O.component X (O.ofCompact c)` are nonzero, and `O.ofCompact c` is Schwartz
   for every family of linear forms. This is MW's remark that compactly
   supported functions are Schwartz, read in $I_{ac}(\widetilde G(F),\omega)$.

## Why it holds

A compactly supported test meets only finitely many fibres of the locally
constant height, which gives clauses 1 and 4. On the slice of height $X$ one
has $e^{l(H(g))}e^{l(\text{origin})}=e^{l(X)}$. Twisting $\rho$ by a character
$\chi$ replaces $\rho(f)$ by $\rho(\chi f)$. Hence the twisted character of
$\tilde\pi_{\tilde\lambda}$ at $\phi=\sum_X(1_X\circ\widetilde H)\phi$ is
$\sum_X e^{l(X)}T((1_X\circ\widetilde H)\phi)$. Clause 3 is the case
$l=i\mu$, where the finite sum is the series (4).

For orbital classes, `O.component X` is induced by `D.slice X`, so
`O.component X (mkQ φ) = mkQ (D.slice X φ)`, which is the first clause. For a
compact class $c=\texttt{mkQ}\,f$, the class `O.ofCompact c` is the class of
`D.includeTest f`. Its components vanish outside the finitely many heights met
by the support of $f$, which gives the second clause.

## Choices

- Heights are measured from the base point $X_0$, so that the height lattice
  is the linear lattice $\Lambda$ and the twists are parametrized by the
  complex dual of $\mathcal A_{\widetilde G}$ (see the section "Choices" of
  `Langlands/Stabilization/Local/Schwartz/FourierSeries.md`).
- The twisted characters are distributions. They depend on the Haar measure
  `dg`, as in MW's remark of VIII.1.3 that characters live in
  $D_{\rm temp}(\widetilde G(F),\omega)\otimes\mathrm{Mes}(G(F))^*$ once
  viewed as functions.
