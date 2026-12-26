# Proof of locality and ray sums for scaled coefficients

`scaledRhoLaws` proves [`ScaledRhoLaws`](ScaledRhoStatement.md), the
coefficient calculation of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.8(7)–(8), printed pp. 206–208.
It is `scaledRhoLaws_of_laws` applied to three results of the Library:
`rootIntervals` ([`RootIntervals`](RootIntervalsStatement.md), proved in
[`RootIntervals`](RootIntervals.md)), `rootScalingLaws`
([`RootScalingLaws`](RootScalingStatement.md), proved in
[`RootScalingProof`](RootScalingProof.md)) and `splitRhoLaws`
([`SplitRhoLaws`](ModifiedRhoStatement.md), proved in
[`ModifiedRhoProof`](ModifiedRhoProof.md)). The theorem
`scaledRhoLaws_of_laws` derives `ScaledRhoLaws` from these three
statements taken as hypotheses.

Notation. Let $R$ be a root set, $B$ admissible, $a$ a Levi flat of $R$
and $b\subseteq a$ a subspace. Write $j(\delta)=B(\delta)^{-1}\delta$
(`scaledRoot`), $r_a$ and $r_b$ for the orthogonal projections
(`restrictedRoot`), $T$ = `restrictedB R B a` for the nonzero $r_a(j(\delta))$,
and $U$ for the nonzero $r_a(\delta)$, $\delta\in R$. Write
$p\sim q$ (`OnRay p q`) when $q=tp$ for a rational $t>0$. This relation is
reflexive, symmetric and transitive (`onRay_refl`, `OnRay.symm`,
`OnRay.trans`), preserves nonvanishing (`OnRay.ne_zero`), is preserved
by $r_b$ (`OnRay.restrict`), and `rationalRay S p` is the set of
$q\in S$ with $p\sim q$ (`mem_rationalRay`). Hence
`rationalRay_congr`: $p\sim q$ implies `rationalRay S p = rationalRay S q`.

## Integrality on scaled rays

`scaled_intervals` applies `RootIntervals` to the scaled roots
$j(R)$ = `scaledRoots R B` and the flat $a$. By `RootScalingLaws`,
$j(R)$ is a root set and `leviSpaceOf (scaledRoots R B) h = leviSpaceOf R h`
for every $h$, so $a$ is a Levi flat of $j(R)$. The set
$(r_a(j(R)))\smallsetminus\{0\}$ of `RootIntervals` is $T$ by definition.
This gives the indivisible system of $T$ and, from the interval clause:
if $\beta$ is indivisible in $T$, $\gamma\in T$ and $\beta\sim\gamma$,
then $\gamma=n\beta$ for an integer $n>0$.

`onRay_restrict_scaledRoot`: for $\delta\in R$,
$r_a(j(\delta))=B(\delta)^{-1}r_a(\delta)$ with $B(\delta)\in\mathbb Q_{>0}$
by admissibility, so $r_a(\delta)\sim r_a(j(\delta))$. The helpers
`mem_restrictedB` and `mem_restrictedRoots_erase` describe membership in
$T$ and $U$ by a root $\delta$ with $r_a(j(\delta))$ or $r_a(\delta)$
equal to the given nonzero vector.

## Clause (2): rays of indivisible scaled roots

Let $\beta$ be indivisible in $T$. Every positive integral multiple of
$\beta$ is on its rational ray, and conversely the members of $T$ on the
ray are integral multiples by `scaled_intervals`; so
`rationalRay T β = positiveMultiples T β`.

`ordinaryRootsAt R B a β` is the set of nonzero $r_a(\delta)$ for
$\delta\in R$ with $r_a(j(\delta))\in\mathbb Z\beta$, a subset of $U$.
Conversely let $\gamma=r_a(\delta)\in U$ with $\beta\sim\gamma$. Then
$\beta\sim r_a(j(\delta))$, which is nonzero and lies in $T$, so it is
$n\beta$ with $n\in\mathbb Z_{>0}$ and $\delta$ belongs to
`multipleRootsB R B a β`. Hence the two rational rays of $\beta$ agree.

## Clause (1): integral selection

Fix $\alpha\in b$ and let $S$ be the set of $\delta\in R$ with
$r_b(r_a(j(\delta)))\in\mathbb Z\alpha$, and $T'$ = `restrictedB S B a`.

- `T' = T.filter …`: both sides are the nonzero $r_a(j(\delta))$,
  $\delta\in R$, with $r_b(r_a(j(\delta)))\in\mathbb Z\alpha$; compare
  with `mem_restrictedB` on both sides.
- For $\beta\in T'$, write $r_b(\beta)=k\alpha$. If $\delta\in R$ and
  $r_a(j(\delta))=n\beta$, then
  $r_b(r_a(j(\delta)))=nk\,\alpha$ by linearity of $r_b$
  (`restrict_zsmul`), so $\delta\in S$. Hence
  `multipleRootsB S B a β = multipleRootsB R B a β`.
- Let $c=c'$ on $T'$. Since $T'\subseteq T$, $0\notin T'$. For
  $\beta\in T'$ every positive multiple $n\beta\in T$ satisfies
  $r_b(n\beta)=nk\,\alpha$ (`restrict_nsmul`), so it is in $T'$; thus $T$
  and $T'$ have the same positive multiples of $\beta$, on which
  $c=c'$. The locality clause of `SplitRhoLaws` gives
  `splitRho T c β = splitRho T' c' β`.
- In `projectedRho b T (splitRho T c) α` the sum runs over
  $\beta\in T$ with $r_b(\beta)=\alpha=1\cdot\alpha$, which are exactly
  the $\beta\in T'$ with $r_b(\beta)=\alpha$. Summing the previous
  equality over them gives the equality of the projected values at
  $\alpha$.

## Clause (3): ray sums

Assume the locality hypothesis: for $\beta$ indivisible in $T$ and
$\gamma$ in `rationalRay U β`, the ordinary coefficient of the model
`D β` at $\gamma$ is $\tau(\gamma)$. Let $\rho$ = `scaledRhoSplit R B a D u`,
which is `splitRho T c` for $c$ = `scaledLeading R B a D u`.

First sum. Let $\beta\in T\cup U$. There is $\beta'\in T$ with
$\beta\sim\beta'$: take $\beta'=\beta$ if $\beta\in T$, and
$\beta'=r_a(j(\delta))$ if $\beta=r_a(\delta)\in U$
(`onRay_restrict_scaledRoot`). By the indivisible system,
$\beta'=n\beta_0$ for an indivisible $\beta_0\in T$ and $n>0$, so
$\beta_0\sim\beta$ and both rational rays of $\beta$ are those of
$\beta_0$ (`rationalRay_congr`). Then

$$\sum_{\gamma\in\mathrm{ray}_T(\beta_0)}\rho(\gamma)
=\sum_{\gamma\in P_T(\beta_0)}\rho(\gamma)=c(\beta_0)
=\sum_{\gamma\in\mathrm{ray}_{G_{\beta_0}}(\beta_0)}\rho^{G_{\beta_0}}(\gamma)
=\sum_{\gamma\in\mathrm{ray}_U(\beta_0)}\tau(\gamma),$$

where $\mathrm{ray}_{G_{\beta_0}}(\beta_0)$ is
`rationalRay (ordinaryRootsAt R B a β₀) β₀` and $\rho^{G_{\beta_0}}$ is
`(D β₀).ordinary u`. The equalities use clause (2), the sum over positive
multiples in `SplitRhoLaws`, the definition of `scaledLeading` at
$\beta_0\in T$, clause (2) for `ordinaryRootsAt` and the locality
hypothesis.

Second sum. `sum_rationalRay_projectedRho`: for $\alpha\neq 0$ in $b$
and any finite $X\subseteq a$ and $f$, the sum of `projectedRho b X f`
over the nonzero restrictions of $X$ on the rational ray of $\alpha$ is
$r_b$ of the sum of $f(\beta)$ over the $\beta\in X$ with
$\alpha\sim r_b(\beta)$. Indeed such $r_b(\beta)$ is nonzero and lies on
the ray, and `sum_fiberwise_of_maps_to` groups the $\beta$ by the value of
$r_b(\beta)$. Both sides of the second equality are of this form, with
$(X,f)=(T,\rho)$ and $(U,\tau)$; here $\alpha\in T_0\cup U_0$ is nonzero.

`sum_filter_eq_of_raySums` then compares
$\sum_{\beta\in T,\ \alpha\sim r_b(\beta)}\rho(\beta)$ with
$\sum_{\beta\in U,\ \alpha\sim r_b(\beta)}\tau(\beta)$. The predicate
$\alpha\sim r_b(\beta)$ is constant along rational rays in $a$ by
`OnRay.restrict`. For finite $X,Y$ with equal sums on the rational ray of
every member of $X\cup Y$, and a predicate $P$ stable along rays, the sums
over the members satisfying $P$ agree: `sum_filter_eq_sum_rays` groups
each side by the rational rays of $X\cup Y$ through members satisfying
$P$, and the part of $X$ (or $Y$) on the class of $z$ is
`rationalRay X z` (or `rationalRay Y z`). The first sum supplies the
hypothesis. Several rays of $a$ may thus project to one ray of $b$, and no
indivisible representative on $b$ is chosen.

## Decidability instances

The lemmas `sum_filter_eq_sum_rays`, `sum_filter_eq_of_raySums` and
`sum_rationalRay_projectedRho` take `DecidableEq` as an instance
argument. The unions and erasures in `ScaledRhoLaws` were elaborated on
the concrete subtypes, and these lemmas then match them by instance
synthesis rather than through a generic classical instance.
