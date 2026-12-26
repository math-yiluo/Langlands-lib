# Restriction of chamber sums and the inductive vanishing step

`Langlands.Stabilization.Local.Schwartz.vanishing` proves
[`VanishingStatement`](Vanishing.md), the conjunction of
`ChamberRestrictionStatement` (theorem `chamberRestriction`) and
`VanishingStepStatement` (theorem `vanishingStep`). The statement is the
analytic core of the Proposition of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.1.8 "Une propriété d'annulation",
printed pp. 952–954 (PDF pp. 392–394). The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

The proof uses two results proved in modules that this file imports:

- `Langlands.Stabilization.Local.Spectral.shiftedCoefficient`
  (`ShiftedCoefficientStatement`, module
  `Langlands.Stabilization.Local.ShiftedCoefficientProof`). For two shifts
  $\nu,\nu'$ that are both deep for the same linear form $w$
  (`DeepShift w ν L`, `DeepShift w ν' L`), the denominator does not vanish on
  the contour of $\nu$, and the shifted Fourier coefficients of a function with
  poles in `L` agree on the two contours. The same module gives
  `contour_monomial` and `shifted_monomial`: on any contour, the coefficient of
  the monomial $e^{\langle\lambda,y\rangle}$ at $x$ is $1$ if $y=x$ and $0$
  otherwise.
- `Langlands.Stabilization.Local.Chamber.chamberInversion`
  (`ChamberInversionStatement`, module
  `Langlands.Stabilization.Local.ChamberInversionProof`). Every chamber of a
  symmetric root set has a `Direction` $w$, and `DeepShift w (t • w) L` holds
  for all large $t$ when `L` lies on the coroot rays.

## Signs of directions

Let $S\subseteq R$ be stable under $r\mapsto-r$. Let $P$ be a chamber of $R$
and $Q$ a chamber of $S$ such that every root of $S$ in $P$ lies in $Q$. This
holds for $Q=$ `restrictChamber h P` $=P\cap S$, and for $S=R$, $Q=P$. Let $w$
be a direction of $P$ and $w'$ a direction of $Q$. The private lemma
`same_sign` shows that $w$ and $w'$ have the same sign on
`restrictedRoot a r` for every $r\in S$ whose restriction is nonzero. Write
$P$ as `posSet R p` with $p$ regular (`mem_parabolics_iff`). Regularity
gives $\langle r,p\rangle\neq0$. If $\langle r,p\rangle>0$, then $r\in P$,
hence $r\in Q$, and both forms are positive on the restricted root of $r$
(`DualPositive`). If $\langle r,p\rangle<0$, then $-r\in P$ because $-r\in R$.
Hence $-r\in Q$ because $-r\in S$. Both forms are positive on the restricted
root of $-r$, which is minus the restricted root of $r$.

Let `L` lie on the coroot rays of $S$. Every exponent of `L` is
$s\cdot$`restrictedRoot a r` with $s>0$, $r\in S$ and nonzero restriction.
So the lemma `deepShift_transfer` follows: a shift that is deep for $w'$ with
respect to `L` is deep for $w$. The inequalities on $|c_p|$ and
$e^{\nu(x_p)}$ do not change. Only the sign condition on the direction is
transferred.

## Continuity on the contours

On the contour of $\nu$ the monomial $e^{\langle\lambda,x\rangle}$ equals
$e^{\nu(x)}$ times the continuous character `phase x`
(`contour_monomial`, `phase_continuous`). An induction over
`Algebra.adjoin` shows that every element of `regular Λ` is continuous along the
contour, and an induction on the list shows that `denominator L` is
continuous. If `HasPolesIn L f` holds and the denominator does not vanish on
the contour, $f$ equals the quotient of a regular function by the
denominator there, so it is continuous along the contour. The torus
`RealTorus Λ` is compact (`FullLattice.compact`), so these functions, times
$e^{-\langle\lambda,x\rangle}$, are integrable for the Haar measure.

## The restriction of chamber sums

Let $(w,\nu)$ be deep for the chambers of $R$ and $(w',\nu')$ deep for the
chambers of $S$, both with respect to `L`. For each chamber $P$ of $R$ put
$Q=P\cap S$. By `deepShift_transfer`, $\nu'_Q$ is deep for $w_P$. Then
`shiftedCoefficient`, applied to $w_P$, $\nu_P$ and $\nu'_Q$, gives
$I(\nu_P,x,f)=I(\nu'_{P\cap S},x,f)$. This is the replacement of
$\nu_{\widetilde S}$ by $\nu_{\widetilde S'}$ with
$\widetilde S'=\widetilde S\cap\widetilde L$ on p. 953 of the source.
Grouping the chambers $P$ by $P\cap S$ (`Finset.sum_comm`,
`Finset.sum_ite_eq`) turns $\sum_P\omega_P(x)\,I(\nu'_{P\cap S},x,f)$ into
$\sum_Q\big(\sum_{P\cap S=Q}\omega_P(x)\big)I(\nu'_Q,x,f)$. The inner sums
are `restrictWeights h ω Q x`.

## The inductive step

Fix a family $(w,\nu)$ deep for `L` and a lattice point $x$. Put
$c_y=$ `chamberCoefficient σ ω ν₀ J y`. Let $T$ be the finite set of $y$ with
$c_y\neq0$, so that $C(\lambda)=\sum_{y\in T}c_ye^{\langle\lambda,y\rangle}$.

1. Splitting. For each chamber $P$, the first component of
   `shiftedCoefficient` shows that `denominator L` does not vanish on the
   contour of $\nu_P$. There $\Theta=J-C-\sum_iF_i$. The functions $J$, $C$ and
   $F_i$ are continuous along this contour. For $F_i$ this uses that
   $(w,\nu)$ is also deep for the sublist $L'_i$. Linearity of the integral
   gives
   $I(\nu_P,x,\Theta)=I(\nu_P,x,J)-I(\nu_P,x,C)-\sum_iI(\nu_P,x,F_i)$.
2. The term $C$. By `shifted_monomial`, $I(\nu_P,x,C)=\sum_{y\in T}c_y\,
   [y=x]=c_x$. Here $c_x=0$ when $x\notin T$. This is the orthogonality of
   characters behind formula (5) of the source.
3. The term $J$. For each $P$, $w_P$ and $w_{0,P}$ are directions of the same
   chamber. By `deepShift_transfer` with $S=R$, $\nu_{0,P}$ is deep for $w_P$.
   So `shiftedCoefficient` gives $I(\nu_P,x,J)=I(\nu_{0,P},x,J)$. Hence
   $\sum_P\omega_P(x)I(\nu_P,x,J)=c_x$. This is the sum (3) of the source.
4. The terms $F_i$. `chamberInversion` for the symmetric set $S_i$ supplies
   a direction $w'_Q$ for each chamber $Q$ of $S_i$ and a multiple
   $\nu'_Q=t_Q w'_Q$ that is deep for $L'_i$. Since $(w,\nu)$ is deep for
   $L'_i$, `chamberRestriction` rewrites
   $\sum_P\omega_P(x)I(\nu_P,x,F_i)$ as the chamber sum of $F_i$ over the
   chambers of $S_i$ with the weights `restrictWeights (hS i) ω` and the family
   $(w',\nu')$. This sum vanishes by hypothesis. These are the terms (4) of
   the source with $\widetilde L\neq\widetilde M$.
5. Assembly. With $\sum_P\omega_P(x)=1$ (`IsPartition.total`), the chamber
   sum of $\Theta$ at $x$ is $c_x-1\cdot c_x-\sum_i0=0$.

## Comparison with the source

The source proves the Proposition by induction on the Levi spaces. It uses
the decomposition of
$I^{\widetilde M}(\tilde\pi,\lambda,{}^c\theta^{\widetilde G}_{\widetilde M}(f))$
from the definition VIII.1.5 (1). In `VanishingStepStatement` that
decomposition is the hypothesis $\Theta=J-C-\sum_iF_i$, and the induction
hypothesis is the vanishing of the chamber sums of the $F_i$. The Lean proof
follows the source term by term. The source shifts contours across regions
without polar hyperplanes. The Lean proof instead uses
`ShiftedCoefficientStatement`, whose proof works on one contour at a time.
The source also replaces all points $\nu_{\widetilde S}$ by $0$ in the term
$\widetilde L=\widetilde M$. That function has no poles, so this is the same as
step 2: the coefficients of a finite exponential sum do not depend on the
contour.
