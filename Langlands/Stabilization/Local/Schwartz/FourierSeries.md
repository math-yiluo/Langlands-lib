# Fourier series on the imaginary torus and on shifted contours

The module `Langlands.Stabilization.Local.Schwartz.FourierSeries` states the
Fourier analysis on a compact real torus that Mœglin and Waldspurger use to
define Schwartz functions in the non-archimedean chapter of the stabilisation
of the twisted trace formula (VIII.1.7). There a test function is
almost compact, so the twisted character of a tempered representation can be
evaluated only on one height slice at a time. These values are the Fourier
coefficients $X\mapsto I^{\widetilde G}(\tilde\pi,X,\phi)$ on the lattice
$\widetilde{\mathcal A}_{\widetilde G,F}$. The function $\phi$ is *Schwartz*
when they decrease rapidly. Three facts of Fourier analysis then give the
smooth function $\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi,\tilde\lambda,\phi)$
on the imaginary torus, its converse, and the inversion formula on a shifted
contour once that function continues rationally. The module states these three
facts for an arbitrary full lattice. The application to twisted characters is
outside this module.

## Sources

- C. Mœglin, J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2, Progress in Mathematics 317 (2016), VIII.1.7 "Fonctions de
  Schwartz", printed pp. 950–952 (PDF pp. 390–392): formula (4) and the
  sentence after it ("C'est une fonction $C^\infty$ de $\tilde\lambda$.
  Inversement, ..."), the definition of $I^{\widetilde G}(\tilde\pi,\nu,X,\phi)$
  and the inversion formula on $\mathrm{Re}(\lambda)=\nu$ on p. 952. The
  conventions on the compact torus $i\mathcal A^*_{\widetilde M}/i\mathcal
  A^\vee_{\widetilde M,F}$ (total mass $1$), on rational functions in
  exponential coordinates and on the affine dual are those of VIII.1.2,
  printed pp. 936–938 (PDF pp. 376–378).

## Definitions

Let $V$ be a real vector space with a full lattice $\Lambda$ (the predicate
`FullLattice Λ` of `Langlands.Stabilization.Local.SpectralMeasure`: some real
basis of $V$ spans $\Lambda$ over $\mathbb Z$). The imaginary torus is
`RealTorus Λ`, the quotient of the real dual $V^*$ by the periods
$\{\mu : \mu(\Lambda)\subset 2\pi\mathbb Z\}$. The point $\mu$ stands for
$i\mu\in iV^*$. The character attached to $x\in\Lambda$ is
`phase x μ` $=e^{i\langle\mu,x\rangle}$, and $\sigma$ is the Haar probability
measure on the torus. The complex torus `Torus Λ`, the regular (Laurent
polynomial) functions `regular Λ`, the monomials `monomial x`, the contour
`contour ν t` $=\nu+it$ and the shifted coefficient
`shifted σ ν F x` $=\int F(\nu+it)\,e^{-\langle\nu+it,x\rangle}\,d\sigma(t)$ are
those of `Langlands.Stabilization.Local.AffineRational` and
`Langlands.Stabilization.Local.ShiftedCoefficient`.

- `RapidlyDecreasing c` for $c:\Lambda\to\mathbb C$: for every real linear
  form $l$ on $V$ and every $N\in\mathbb N$, $|l(x)|^N\|c(x)\|$ is bounded on
  $\Lambda$. When $V$ is finite dimensional, applying this to the coordinate
  forms of a basis gives the usual condition: $(1+\|x\|)^N|c(x)|$ is bounded
  for every $N$ and any norm.
- `TorusSmooth F` for $F$ on the imaginary torus: for every finite family
  $e_1,\dots,e_n$ of real linear forms, $s\mapsto F(\sum_i s_ie_i \bmod
  \text{periods})$ is $C^\infty$ on $\mathbb R^n$. Taking for $e$ a basis of
  $V^*$ shows that this is ordinary smoothness on the torus.
- `torusCoefficient σ F x` $=\int F(\mu)\,e^{-i\langle\mu,x\rangle}\,d\sigma(\mu)$,
  the Fourier coefficient $\int_{i\mathcal A^*_{\widetilde G,F}}
  I^{\widetilde G}(\tilde\pi_{\tilde\lambda},\phi)e^{-\langle\tilde\lambda,X\rangle}d\lambda$
  defined at the start of VIII.1.7, after the change of variables
  $\tilde\lambda=i\mu$.
- `series c μ` $=\sum_{x\in\Lambda}e^{i\langle\mu,x\rangle}c(x)$, MW's formula
  (4). The sum is `tsum` and is $0$ when the family is not summable. The
  statement asserts summability where it is used.

## Statement

`FourierSeriesStatement`: for every real vector space $V$, every full lattice
$\Lambda\subset V$ and the Haar probability measure $\sigma$ on the imaginary
torus,

1. *(synthesis)* if $c$ is rapidly decreasing, then for every $\mu$ the family
   $x\mapsto e^{i\langle\mu,x\rangle}c(x)$ is summable, `series c` is smooth on
   the torus, and its Fourier coefficients are $c$;
2. *(analysis)* if $F$ is smooth on the torus, then its Fourier coefficients
   are rapidly decreasing and their Fourier series is $F$;
3. *(shifted contour)* let $F$ be a function on the complex torus and $d,g$
   regular functions with $F(z)d(z)=g(z)$ wherever $d(z)\ne0$. For every
   $\nu\in V^*$ such that $d$ does not vanish on the contour
   $\{\nu+it\}$, and every $t$, the family
   $x\mapsto e^{\langle\nu+it,x\rangle}\,\mathtt{shifted}\,\sigma\,\nu\,F\,x$ is
   summable with sum $F(\nu+it)$.

In MW's notation, clause 1 says that for a Schwartz function $\phi$ the series
(4) defines a $C^\infty$ function of $\tilde\lambda$. Clause 2 is the converse
stated after it: a smooth function whose Fourier coefficients are
$X\mapsto I^{\widetilde G}(\tilde\pi,X,\phi)$ forces these coefficients to
decrease rapidly. With $F$ the rational continuation of
$\tilde\lambda\mapsto I^{\widetilde G}(\tilde\pi,\tilde\lambda,\phi)$, clause 3
is the inversion formula
$I^{\widetilde G}(\tilde\pi,\tilde\lambda,\phi)=\sum_X e^{\langle\tilde\lambda,X\rangle}
I^{\widetilde G}(\tilde\pi,\nu,X,\phi)$ for $\mathrm{Re}(\lambda)=\nu$. The
hypothesis that $d$ does not vanish on the contour is MW's hypothesis that the
continuation has no pole there. A rational function is a quotient $g/d$, and its
poles are the zeros of $d$ when the quotient is reduced. MW's Remark after the
inversion formula is the reason clause 3 fixes $\mathrm{Re}(\lambda)=\nu$: the
series need not converge elsewhere, and when it does its sum need not be the
continuation.

## Why it holds

Choose a basis $b$ of $\Lambda$. The dual basis multiplied by $2\pi$ spans the
periods, so the torus is $(\mathbb R/2\pi\mathbb Z)^n$ and the phases are the
characters $\theta\mapsto e^{i\langle m,\theta\rangle}$, $m\in\mathbb Z^n$.
Every continuous character of the torus is a phase, because the lattice dual to
the periods is $\Lambda$. Clauses 1 and 2 are then the classical facts on
Fourier series of smooth periodic functions. Differentiating under the sum
multiplies the coefficients by polynomials in $x$, and integrating by parts
multiplies them by $(i\langle e,x\rangle)^{-1}$. Orthogonality of the phases
gives the coefficients of a synthesis. The Library has these facts in
coordinates in `Langlands.Analysis.PeriodicFourier`:
`summable_pow_mul_norm_coeff`, `contDiff_synth` and `coeff_synth`.

For clause 3, write $h(t)=F(\nu+it)$. Products of monomials are monomials, so a
regular function restricted to the contour is a trigonometric polynomial in
$t$. Hence $h=g(\nu+i\,\cdot)/d(\nu+i\,\cdot)$ is smooth on the torus. Since
$e^{-\langle\nu+it,x\rangle}=e^{-\nu(x)}e^{-i\langle t,x\rangle}$, the shifted
coefficient is $e^{-\nu(x)}$ times the Fourier coefficient of $h$, and
$e^{\langle\nu+it,x\rangle}$ restores the factor $e^{\nu(x)}$. Clause 2
applied to $h$ gives the absolutely convergent inversion.

## Choices

- The lattice $\Lambda$ is linear, not affine. In MW, $\widetilde{\mathcal
  A}_{\widetilde G,F}$ is a coset of $\mathcal A_{\widetilde G,F}$, and
  $e^{\langle\tilde\lambda,X\rangle}$ depends on a lift $\tilde\lambda$ of
  $\lambda$. Fix $X_0\in\widetilde{\mathcal A}_{\widetilde G,F}$ and take the
  lift with $\tilde\lambda(X_0)=0$ (the section at the end of VIII.1.2). Then
  $e^{\langle\tilde\lambda,X\rangle}=e^{\langle\lambda,X-X_0\rangle}$, functions
  satisfying VIII.1.2 (2) become functions on the torus of
  $\mathcal A_{\widetilde G,F}$, and $X$ is replaced by $X-X_0\in\Lambda$.
- Rapid decay is tested against all real linear forms, so that no norm on $V$
  has to be chosen. Smoothness on the torus is likewise tested along all finite
  families of linear forms, so that no topology or basis on the real dual has
  to be chosen.
- Clause 3 asks for one clearing denominator $d$ that does not vanish on the
  contour, and it is stated for an arbitrary function $F$ on the complex torus.
  Values of $F$ at the zeros of $d$ do not matter, since the contour avoids
  them.
