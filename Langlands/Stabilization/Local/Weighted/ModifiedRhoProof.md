# Proof of finite inversion on positive multiples

`splitRhoLaws` proves [`SplitRhoLaws`](ModifiedRhoStatement.md), the
finite calculation behind the split coefficients of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.4,
printed pp. 191–193.

Fix a finite set $R$ of vectors with $0\notin R$ and a function $c$.
Write $\rho_k$ for `splitRhoAux R c k` and $\rho=\rho_{|R|}$ for
`splitRho R c`. Let $H(\beta)$ = `higherMultiples R β` be the set of
elements $n\beta\in R$ with $n>1$, and $P(\beta)$ = `positiveMultiples R β`
the set of elements $n\beta\in R$ with $n>0$. By definition $\rho_0=0$,
and $\rho_{k+1}(\beta)$ is $c(\beta)-\sum_{\gamma\in H(\beta)}\rho_k(\gamma)$
for $\beta\in R$ and $0$ otherwise (`splitRhoAux_succ_of_mem`,
`splitRhoAux_of_not_mem`).

## Positive multiples

The lemmas of the section `Multiples` use only a normed additive group.

- `positiveMultiples_eq_insert`: for $\beta\in R$,
  $P(\beta)=\{\beta\}\cup H(\beta)$, the case $n=1$ giving $\beta$.
- `mem_higherMultiples_iff`: $H(\beta)$ consists of the elements of
  $P(\beta)$ of the form $n\beta$ with $n>1$. Hence
  `higherMultiples_congr`: two sets $R,R'$ with the same positive multiples
  of $\beta$ have the same higher multiples of $\beta$.
- `mem_positiveMultiples_of_nsmul`: since $m(n\beta)=(mn)\beta$, for $n>0$
  every positive multiple of $n\beta$ in $R$ is a positive multiple of
  $\beta$ in $R$. Consequently `positiveMultiples_nsmul_eq`: if $R$ and $R'$
  have the same positive multiples of $\beta$, they have the same positive
  multiples of $n\beta$ for every $n>0$.

## A rank that decreases along higher multiples

`largerNormCount R β` is the number of $\delta\in R$ with
$\|\beta\|<\|\delta\|$. In a real normed space,
`norm_lt_norm_nsmul` gives $\|\beta\|<n\|\beta\|=\|n\beta\|$ for
$\beta\neq 0$ and $n>1$. Therefore:

- `largerNormCount_lt`: for $\beta\ne 0$ and $\gamma\in H(\beta)$ the
  rank of $\gamma$ is strictly smaller than that of $\beta$. Every
  $\delta$ with $\|\gamma\|<\|\delta\|$ also has $\|\beta\|<\|\delta\|$,
  and $\gamma$ itself is counted for $\beta$ but not for $\gamma$.
- `largerNormCount_lt_card`: for $\beta\in R$ the rank is less than
  $|R|$, because $\beta$ is not counted.
- `not_mem_higherMultiples_self`: $\beta\notin H(\beta)$ for
  $\beta\ne 0$. With `positiveMultiples_eq_insert` this gives
  `sum_positiveMultiples`:
  $\sum_{\gamma\in P(\beta)}f(\gamma)=f(\beta)+\sum_{\gamma\in H(\beta)}f(\gamma)$
  for $\beta\in R$.

## Stabilization

`splitRhoAux_stable` proves by induction on $n$: if $\beta\notin R$ or
the rank of $\beta$ is less than $n$, then $\rho_k(\beta)=\rho_n(\beta)$
for all $k\ge n$. Off $R$ both values are $0$. For $\beta\in R$ and
$k=j+1\ge n+1$ both values are $c(\beta)$ minus the sums of $\rho_j$ and
$\rho_n$ over $H(\beta)$. Each $\gamma\in H(\beta)$ lies in $R$ and has
rank less than that of $\beta$, hence less than $n$, so the induction
hypothesis gives $\rho_j(\gamma)=\rho_n(\gamma)$. Taking $n=|R|$,
`splitRhoAux_eq_splitRho` gives $\rho_k=\rho$ for all $k\ge |R|$. This
is the first assertion of `SplitRhoLaws`.

## Vanishing, subtraction and inversion

- `splitRho_of_not_mem`: $\rho(\beta)=0$ for $\beta\notin R$.
- `splitRho_of_mem`: for $\beta\in R$, writing $\rho=\rho_{|R|+1}$ and
  unfolding one step gives
  $\rho(\beta)=c(\beta)-\sum_{\gamma\in H(\beta)}\rho(\gamma)$.
- `sum_positiveMultiples_splitRho`: by `sum_positiveMultiples` and the
  subtraction formula, $\sum_{\gamma\in P(\beta)}\rho(\gamma)=c(\beta)$
  for $\beta\in R$.

## Uniqueness

`eq_splitRho_of_sum` assumes $\sum_{\gamma\in P(\beta)}f(\gamma)=c(\beta)$
for all $\beta\in R$ and proves by induction on $n$ that
$f(\beta)=\rho(\beta)$ for $\beta\in R$ of rank less than $n$. By
`sum_positiveMultiples`, $f(\beta)=c(\beta)-\sum_{\gamma\in H(\beta)}f(\gamma)$.
Comparing with the subtraction formula, it suffices that $f=\rho$ on
$H(\beta)$, which is the induction hypothesis. `splitRhoLaws` applies
this with $n=|R|$.

## Root lines

`splitRhoAux_mem_span` proves by induction on $k$, without the rank:
if $c(\beta)\in\mathbb R\beta$ for every $\beta\in R$, then
$\rho_k(\beta)\in\mathbb R\beta$ for all $\beta$. The value $0$ lies on
every line, and for $\beta\in R$ each $\gamma=n\beta\in H(\beta)$ has
$\rho_k(\gamma)\in\mathbb R\gamma\subseteq\mathbb R\beta$. In
`splitRhoLaws` the conditions $c(\beta)=t\beta$ and $\rho(\beta)=t\beta$
are translated to and from membership in the span of $\beta$ by
`Submodule.mem_span_singleton`.

## Locality

`splitRhoAux_congr` proves by induction on $k$: if $\beta\in R$,
$R$ and $R'$ have the same positive multiples of $\beta$, and $c=c'$ on
them, then $\rho_k(\beta)=\rho'_k(\beta)$, where $\rho'_k$ is the
iteration for $R',c'$. Since $\beta$ is a positive multiple of itself,
$\beta\in R'$ and $c(\beta)=c'(\beta)$. By `higherMultiples_congr` both
sums run over the same set. Each $\gamma=n\beta$ in it satisfies the
hypotheses at $\gamma$ by `positiveMultiples_nsmul_eq` and
`mem_positiveMultiples_of_nsmul`, so the induction hypothesis applies.
`splitRho_congr` evaluates both iterations at $k=\max(|R|,|R'|)$, where
stabilization for $R$ and for $R'$ (using $0\notin R'$) identifies them
with $\rho(\beta)$ and the value of `splitRho R' c'` at $\beta$.

## Scope of the hypotheses

The lemmas of the section `Norms` assume a real normed space and those of
`Multiples` only a normed additive group. The inner product and finite
dimensionality in `SplitRhoLaws` are not used.
