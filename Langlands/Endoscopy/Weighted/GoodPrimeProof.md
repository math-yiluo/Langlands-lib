# Only finitely many primes fail the condition at a given rank

`Langlands.Endoscopy.Weighted.waldspurgerGoodEventual` proves
[`WaldspurgerGoodEventualStatement`](GoodPrime.md): for each bound $N$ on
the rank there is a threshold $C$ such that every prime $p>C$ satisfies
`WaldspurgerGood N p`. The finite exclusion property is asserted in
Waldspurger, *Endoscopie et changement de caractéristique*, §1.1,
manuscript p. 6. The proof here gives an explicit threshold,

$$C=\texttt{eventualBound}\,N=N+1+M_N+3\,N\,(4NM_N),\qquad
M_N=\texttt{minorBound}\,N=N!\,4^N ,$$

and controls every test of `RootPrimeTests` through Cramer's rule for
square minors whose entries are root–coroot pairings. It does not need a
bound on the number of roots, because the minors are chosen among the
coroot coordinates.

## Pairings, minors and Cramer's rule

`abs_pairing_le_four` shows $|\langle\alpha_i,\check\alpha_j\rangle|\le4$
for a root datum with finitely many roots. It reads this off the list of
possible pairs of pairings in Mathlib's
`RootPairing.pairingIn_pairingIn_mem_set_of_isCrystallographic`. Thus the
vectors `corootValues R i` are integral with entries in $[-4,4]$.

For a square integral matrix of size $a$ with entries in $[-4,4]$,
Mathlib's `Matrix.det_le` gives $|\det|\le a!\,4^a$, and `minorBound_mono`
bounds this by $M_N$ when $a\le N$. Each entry of the adjugate is the
determinant of the matrix with one row replaced by a standard basis
vector, so it obeys the same bound.

A private lemma extracts a nonsingular square minor from $a$ rows that
are linearly independent over $\mathbb Q$. The rank of the matrix is $a$,
so its columns span $\mathbb Q^a$. Mathlib's `exists_linearIndependent'`
selects a linearly independent subfamily with the same span, which is a
basis of $\mathbb Q^a$ and therefore consists of $a$ columns.

The private lemma `cramer_core` combines these facts. Let $v_1,\dots,v_a$
be linearly independent integral vectors with entries in $[-4,4]$ and
$a\le N$. Let $D\ne0$ be the determinant of a nonsingular minor. Then
$|D|\le M_N$. Take rational coefficients $c_t$ such that
$\sum_t c_tv_t=x$ is integral. Multiplying by the adjugate of the minor
shows that each $Dc_t$ is an integer $y_t$. If moreover the entries of
$x$ lie in $[-4,4]$, then $|y_t|\le 4NM_N$.

## Rank and independence

`card_le_of_linearIndependent_corootValues`: evaluation on all coroots is
a $\mathbb Z$-linear map from the character lattice $\mathbb Z^n$ to
$\mathbb Q^m$ sending each root to its coroot values. Roots whose coroot
values are linearly independent over $\mathbb Q$ are therefore linearly
independent in $\mathbb Z^n$, so there are at most $n$ of them.

`linearIndependent_corootValues` proves the converse. Take an integral
relation among the coroot values of some roots and let $y$ be the same
combination of the roots. Then $y$ vanishes on every coroot, so the root
form $\sum_j\langle y,\check\alpha_j\rangle^2$ of $y$ is zero. Mathlib's
`RootPairing.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero` gives
$y=0$, and independence of the roots makes the relation trivial.
Independence over $\mathbb Z$ and over $\mathbb Q$ agree by
`LinearIndependent.iff_fractionRing`.

## Heights and the Coxeter bound

`abs_height_le` bounds heights. For a base $b$, Mathlib's
`RootPairing.Base.exists_root_eq_sum_int` writes a root as
$\sum_{k\in b}f_k\alpha_k$ with integers $f_k$, and the height is
$\sum_k f_k$ by `RootPairing.Base.height_eq_sum`. The simple roots are
linearly independent in $\mathbb Z^n$, so there are at most $n\le N$ of
them, and their coroot values are independent. Applying the coroot values
to the expansion presents the $f_k$ as coefficients of a combination of
these vectors equal to the coroot values of the root. Since those values
lie in $[-4,4]$, Cramer's rule gives $|Df_k|\le4NM_N$. Because $D$ is a
nonzero integer, $|f_k|\le4NM_N$ and
$|\operatorname{ht}|\le N\cdot4NM_N$.

`coxeterBound_le` deduces $\texttt{Ngo.coxeterBound}\,b\le N\cdot4NM_N+1$
for every base. This uses no reducedness hypothesis.

## The tests

`rootPrimeTests_of_lt` shows that `RootPrimeTests p R` holds whenever
$n\le N$ and $p>C$. Fix linearly independent coroot value vectors
$v_t$ of roots, $t<a$. Then $a\le n\le N$; let $D$ be as in Cramer's rule.

* Saturation. If $\sum_tc_tv_t$ is integral, then each $Dc_t$ is an
  integer, so the reduced denominator of $c_t$ divides $D$ by
  `Rat.den_dvd`. As $0<|D|\le M_N<p$, the prime $p$ does not divide it.
* Affine relations. If $\sum_tc_tv_t$ is the coroot value vector of a
  root, then $K=D(1-\sum_tc_t)=D-\sum_ty_t$ is an integer with
  $|K|\le M_N+N\cdot4NM_N<p$. If $K=0$, then $1-\sum_tc_t=0$. Otherwise
  the reduced numerator divides $K$ by `Rat.num_dvd` and the reduced
  denominator divides $D$. Both $K$ and $D$ are nonzero of absolute value
  less than $p$, so $p$ divides neither.
* Coxeter test. For every base,
  $3(\texttt{Ngo.coxeterBound}\,b-1)\le3N\cdot4NM_N<p$.

Finally `waldspurgerGoodEventual` takes $C=\texttt{eventualBound}\,N$.
Since $C\ge N+1$, every prime $p>C$ satisfies $N+2\le p$, and
`rootPrimeTests_of_lt` supplies the remaining tests at every rank $n\le N$.
