# Vanishing of chamber sums of shifted Fourier coefficients

The module `Langlands.Stabilization.Local.Schwartz.Vanishing` states the
analytic core of the vanishing property in the non-archimedean chapter of
Mœglin and Waldspurger's stabilisation of the twisted trace formula (VIII.1.8,
"Une propriété d'annulation"). For a Levi space $\widetilde M\neq\widetilde G$
and an elliptic tempered representation $\tilde\pi$ of $\widetilde M(F)$, the
Proposition of VIII.1.8 asserts

$$\sum_{\widetilde S\in\mathcal P(\widetilde M)}\omega_{\widetilde S}(X)\,
I^{\widetilde M}(\tilde\pi,\nu_{\widetilde S},X,{}^c\theta^{\widetilde G}_{\widetilde M}(f))=0$$

for every $X$, when the points $\nu_{\widetilde S}$ are "assez positifs". Its
proof is an induction over the Levi spaces $\widetilde L$ between
$\widetilde M$ and $\widetilde G$. The module works with functions on the
complex torus of $\widetilde M$ and states two assertions:

- `ChamberRestrictionStatement`: if the poles of a function lie on the
  hyperplanes of the roots of $\widetilde L$, its chamber sum over
  $\mathcal P(\widetilde M)$ equals the chamber sum over
  $\mathcal P^{\widetilde L}(\widetilde M)$ with the restricted weights;
- `VanishingStepStatement`: the inductive step of the Proposition.

`VanishingStatement` is their conjunction. The module states these
assertions and proves neither.

## Sources

- C. Mœglin, J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2, Progress in Mathematics 317 (2016):
  - VIII.1.8, printed pp. 952–954 (PDF pp. 392–394): the Proposition and its
    proof, with the terms (3), (4) and the formula (5);
  - VIII.1.3, printed pp. 938–939 (PDF pp. 378–379): the points
    $\nu_{\widetilde S}$, the independence of the shifted integrals from
    them, and the definition (1) of ${}^cJ^{\widetilde G}_{\widetilde M}$;
  - VIII.1.2, printed pp. 936–938 (PDF pp. 376–378): rational functions in
    exponential coordinates and the measure of total mass $1$ on the compact
    torus;
  - VIII.1.7, printed pp. 950–952 (PDF pp. 390–392): the shifted Fourier
    coefficients $I^{\widetilde M}(\tilde\pi,\nu,X,\phi)$.

## Setting and notation

The real vector space $\mathcal A_{\widetilde M}$ is a subspace `a` of a
Euclidean space `E`. The finite set `R ⊆ E` contains the roots. The restricted
root `restrictedRoot a r` is the orthogonal projection of `r` to `a`, and the
pole hyperplanes are attached to these vectors. The chambers
$\mathcal P(\widetilde M)$ form the finite set `parabolics R a`. Each chamber
is recorded by its set of roots that are positive at a regular point of `a`.
Fixing an origin in the affine lattice $\widetilde{\mathcal A}_{\widetilde M,F}$,
as in VIII.1.2, makes it a lattice `Λ` in `a` with `FullLattice Λ`. The complex
torus $\mathcal A^*_{\widetilde M,\mathbb C}/i\mathcal A^\vee_{\widetilde M,F}$
in exponential coordinates is `Torus Λ`, and `monomial x` is the function
$\lambda\mapsto e^{\langle\lambda,x\rangle}$. The compact torus is
`RealTorus Λ`, with a Haar probability measure `σ`.

For a linear form $\nu$ on `a` and $f$ on `Torus Λ`, the Library's
`shifted σ ν f x` is the Fourier coefficient
$\int_{\nu+i\mathcal A^*_{\widetilde M,F}} f(\lambda)e^{-\langle\lambda,x\rangle}\,d\lambda$
on the contour shifted by $\nu$. For $f=\lambda\mapsto
I^{\widetilde M}(\tilde\pi,\lambda,\phi)$ this is
$I^{\widetilde M}(\tilde\pi,\nu,x,\phi)$ of VIII.1.7.

The module defines:

- `chamberCoefficient σ ω ν f x`
  $=\sum_{P}\omega_P(x)\,$`shifted σ (ν P) f x`, the sum over the chambers in
  the Proposition, for weights $\omega$ and a shift $\nu_P$ for each chamber;
- `IsDeep w ν L`: every chamber $P$ carries a direction $w_P$
  (`Direction P (w P)`: positive on the restricted roots of $P$, nonnegative on
  the positive chamber), and $\nu_P$ places the whole contour on the side of
  every pole of `L` that $w_P$ selects (`DeepShift (w P) (ν P) L`). This is the
  meaning given to "assez positif" for the poles listed in `L`;
- `HasPolesIn L f`: off the zeros of
  `denominator L` $=\prod_{(x_p,c_p)\in L}(e^{\langle\lambda,x_p\rangle}-c_p)$,
  the product of $f$ with this denominator is a regular (Laurent polynomial)
  function.

The predicate `OnCorootRays (fun r : S => restrictedRoot a r) L` says that every
exponent $x_p$ in `L` is nonzero and is a positive multiple of the restricted
root of some element of `S`. The weights `ω` satisfy `IsPartition ω`: values in
$[0,1]$, support in translated positive chambers, total $1$, as for the
functions $\omega_{\widetilde S}$ of VIII.1.3.

## The restriction of chamber sums

Let `S ⊆ R` be stable under $r\mapsto -r$. In the application `S` is the set
of roots of a Levi space $\widetilde L\in\mathcal L(\widetilde M)$, and
`parabolics S a` is $\mathcal P^{\widetilde L}(\widetilde M)$. The Library's
`restrictChamber h P` is $P\cap S$, the analogue of
$\widetilde S\mapsto\widetilde S\cap\widetilde L$. The weights
`restrictWeights h ω Q x` $=\sum_{P\cap S=Q}\omega_P(x)$ are those MW write as
$\omega_{\widetilde S'}$.

`ChamberRestrictionStatement` asserts: let the poles of $f$ be listed in `L`
on the rays of the restricted roots of `S` (`HasPolesIn L f`). Let $(w,\nu)$
be deep for the chambers of `R` and $(w',\nu')$ deep for the chambers of `S`,
both with respect to `L`. Then

$$\sum_{P}\omega_P(x)\,I(\nu_P,x,f)=\sum_{Q}\Big(\sum_{P\cap S=Q}\omega_P(x)\Big)
I(\nu'_Q,x,f)\qquad(x\in\Lambda).$$

This is the argument of VIII.1.8 that MW call "un argument déjà utilisé
plusieurs fois" (p. 953): first replace $\nu_{\widetilde S}$ by
$\nu_{\widetilde S'}$ with $\widetilde S'=\widetilde S\cap\widetilde L$, then
group the weights. The expected route is as follows. A direction of $P$ and a
direction of $P\cap S$ have the same sign on every restricted root of `S`.
Hence $\nu_P$ and $\nu'_{P\cap S}$ lie on the same side of each pole of $f$,
and `ShiftedCoefficientStatement` lets the contour move from one to the other.

## The inductive step

`VanishingStepStatement` concerns functions $J$, $C$, $\Theta$ and $F_i$
($i$ in a finite type $\iota$) on `Torus Λ`, a list `L` of poles on the rays of
the restricted roots of `R`, and for each $i$ a subset $S_i\subseteq R$ stable
under $r\mapsto-r$ with a sublist $L'_i$ of `L` on the rays of the restricted
roots of $S_i$. Its hypotheses are:

1. `IsPartition ω`. The poles of $J$ are in `L` and those of $F_i$ in $L'_i$.
2. For one deep family $(w_0,\nu_0)$, the coefficients
   $c_x=$ `chamberCoefficient σ ω ν₀ J x` vanish for all but finitely many $x$,
   and $C(\lambda)=\sum_x c_x e^{\langle\lambda,x\rangle}$.
3. Off the zeros of `denominator L`, $\Theta=J-C-\sum_iF_i$.
4. For each $i$, all chamber sums of $F_i$ over the chambers of $S_i$, with
   the weights `restrictWeights (hS i) ω` and any family deep for $L'_i$, vanish.

The conclusion: `chamberCoefficient σ ω ν Θ = 0` for every family $(w,\nu)$
deep for `L`.

### Relation to the Proposition of VIII.1.8

Fix $\widetilde M\neq\widetilde G$, an elliptic $\tilde\pi$ and $f$. In the
notation of MW the functions are:

- $J(\lambda)=J^{\widetilde G}_{\widetilde M}(\tilde\pi_\lambda,f)$. It is
  rational, and its poles lie in a finite family of coroot hyperplanes
  that does not depend on $f$ (VIII.1.3).
- $C(\lambda)=I^{\widetilde M}(\tilde\pi_\lambda,{}^c\phi^{\widetilde G}_{\widetilde M}(f))
  ={}^cJ^{\widetilde G}_{\widetilde M}(\tilde\pi_\lambda,f)$. Since $\tilde\pi$
  is elliptic, the definition VIII.1.3 (1) gives the finite exponential sum of
  hypothesis 2 (VIII.1.3, Proposition (i)). The shift $\lambda$ is absorbed
  by the change of variable on the contour.
- $\Theta(\lambda)=I^{\widetilde M}(\tilde\pi,\lambda,{}^c\theta^{\widetilde G}_{\widetilde M}(f))$,
  continued rationally as in VIII.1.7.
- $F_{\widetilde L}(\lambda)=I^{\widetilde M}(\tilde\pi,\lambda,
  {}^c\theta^{\widetilde L}_{\widetilde M}({}^c\phi^{\widetilde G}_{\widetilde L}(f)))$
  for $\widetilde L\in\mathcal L(\widetilde M)$ with
  $\widetilde L\neq\widetilde M,\widetilde G$. By assertion (2) of VIII.1.8
  for $\widetilde L$, its poles lie on the coroots of $\widetilde L$.

The proof of the Proposition derives from the definition VIII.1.5 (1) the
identity

$$I^{\widetilde M}(\tilde\pi,\lambda,{}^c\theta^{\widetilde G}_{\widetilde M}(f))
=I^{\widetilde M}(\tilde\pi,\lambda,\phi^{\widetilde G}_{\widetilde M}(f))
-\sum_{\widetilde L\in\mathcal L(\widetilde M),\,\widetilde L\neq\widetilde G}
I^{\widetilde M}(\tilde\pi,\lambda,{}^c\theta^{\widetilde L}_{\widetilde M}
({}^c\phi^{\widetilde G}_{\widetilde L}(f))).$$

Here ${}^c\theta^{\widetilde M}_{\widetilde M}$ is the identity and the first
term on the right is $J$, so this is hypothesis 3. The term
$\widetilde L=\widetilde M$ gives $C$. It exists only because
$\widetilde M\neq\widetilde G$. Hypothesis 4 is the Proposition for the
smaller pair $(\widetilde L,\widetilde M)$ and the function
${}^c\phi^{\widetilde G}_{\widetilde L}(f)$. So the Proposition follows from
`VanishingStepStatement` by induction on the Levi spaces.

The expected route for the step follows MW. On a deep contour $\Theta$ is
$J-C-\sum_iF_i$. The chamber sum of $J$ is MW's sum (3); by the independence
of the shifted coefficients from deep shifts it equals $c_x$. The Fourier
coefficient of $C$ on any contour is $c_x$, by orthogonality of the
characters (formula (5)), and $\sum_P\omega_P(x)=1$. The chamber sum of each
$F_i$ is MW's term (4). By `ChamberRestrictionStatement` it is a chamber sum
over the chambers of $S_i$ with the restricted weights, and so vanishes by
hypothesis 4. The integrands are continuous on the compact torus because
deep contours avoid the zeros of `denominator L`, which
`ShiftedCoefficientStatement` asserts.

## What this module does not contain

Assertions (1) and (2) of VIII.1.8 are not stated here: that
${}^c\theta^{\widetilde G}_{\widetilde M}(f)$ is Schwartz, and that
$\lambda\mapsto I^{\widetilde M}(\tilde\pi,\lambda,{}^c\theta^{\widetilde G}_{\widetilde M}(f))$
continues rationally with poles on coroot hyperplanes. Nor is the induction
over Levi spaces formalised: the maps ${}^c\theta$ and ${}^c\phi$ do not
appear, only the functions on the torus that they produce.

## Dependencies

- `Langlands.Stabilization.Local.ChamberInversion`: `Direction`.
- `Langlands.Stabilization.Local.ShiftedCoefficient`: `contour`, `shifted`,
  `DeepShift`.
- `Langlands.Stabilization.Local.ChamberCutoff`: `IsPartition`,
  `restrictChamber`, `restrictWeights`.
- `Langlands.Stabilization.Local.AffineRational`: `Torus`, `RealTorus`,
  `regular`, `monomial`, `denominator`, `OnCorootRays`.
- `Langlands.Stabilization.Local.SpectralMeasure`: `FullLattice` and the Borel
  structure on `RealTorus Λ`.
- `Langlands.LinearAlgebra.GMFamilies`: `parabolics`, `restrictedRoot`.
