# Proof of the mixed descent at and above the top length

`Langlands.Endoscopy.CoTempered.mixedDescent` proves
[`MixedDescentStatement`](MixedDescent.md). The statement isolates the case
of Lemma 7.6.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3 (statement p. 135), in which the added GL block lies on
the distinguished line at or above the top length. For this case the proof
on p. 136 says that the argument of Lemma 7.1.3 (pp. 120–122) applies.
The Lean proof composes four implications: `MixedOccurrenceStatement`,
`MixedGapStatement` and `MixedEndpointStatement` are hypotheses of the
statement, and `MixedPointsStatement` and `HNTRunsStatement` are passed on
to `MixedOccurrenceStatement`. All other inputs come from
`MixedDescent.Data`.

Write $[z]$ for `atom z`, so that $\sigma,\tau$ stand for
$[\texttt{X.code}\,\sigma],[\texttt{X.code}\,\tau]$. Let $F_e$ be
`X.jac b e`, $Q_e$ the divided second derivative, $G_e$ the centered
induction and $L$ the operator adjoining the mixed segment. Write $T$ and
$\eta$ for the old and new Aubert duals `A z` and `A w'`. All classes lie
in the effective cone of finitely supported functions to $\mathbb N$. For
$e\ge t$ "allowed" means $e\equiv d\pmod 2$.

## Vanishing at and above the top length

`reduced`: for allowed $e\ge t$, `Data.absent` says that $(b,e)$ does not
occur in the parameter of $\sigma$. Its multiplicity is therefore zero, and
`Data.bound` for the power $0+1$ is $F_e\sigma=0$.

`mixed`: let $e\ge t$ be allowed. If $d<e$, `Data.commute` gives
$F_e(L\sigma)=L(F_e\sigma)=0$. By `Data.base`, $T$ occurs in $L\sigma$,
so $[T]\le L\sigma$ coefficientwise. An additive operator on the cone
preserves this order, so $F_e[T]\le F_eL\sigma=0$ (`kills_of_support`).
Otherwise $e=d=t$, and `Row.reduced` from `Data.endpoint` gives
$F_d[T]=0$.

## The undivided string

These vanishings are the last hypothesis of `MixedOccurrenceStatement`.
Apply it with $D=F$, top $n$, bottom $t$, the negative realization `H`
and the Aubert exchange. Let `above F t l` apply the undivided operators
$F_{t+2l}^2,\dots,F_{t+2}^2$ in that order. It returns two facts with
$l=(n-t)/2$:

1. $F_t^2\,(\texttt{above}\,F\,t\,l)[\eta]\ne0$;
2. $F_t^2P[\eta]\ne0$ for every operator $P$ with
   $(\texttt{above}\,F\,t\,l)[\eta]=2^{l}\,P[\eta]$.

## One-step data and normalization

`steps`: let $s\ge d$ with $s\equiv d$ and $t\le s+2$. Then `Data` yields
`MixedGap.Steps` with bottom $s$. The parameter and top clauses restrict
from `Data`. The remaining clauses concern lengths $e>s$ of the same
parity, hence $e\ge s+2\ge t$. There absence, pair derivatives, divided
derivatives and commutation come from `Data`. The vanishing of $F_e$ on
$\sigma$ and $T$ comes from `reduced` and `mixed`.

`normalize`: given such `Steps` and $s+2l\le n$, induction on $l$ shows
$$
(\texttt{above}\,F\,s\,l)\,z=2^{l}\,(\texttt{descend}\,Q\,s\,l)\,z
$$
for every class $z$. Each step uses $F_e^2=2Q_e$ (`Steps.divided`) and
additivity.

## The parameter of $\tau$

`Data.param` at $e=n$, with the occurrence `Data.induced` of $\tau$ in
$G_n\sigma$, gives the first conclusion: the parameter of $\tau$ is that
of $\sigma$ plus two copies of $(b,n)$.

## Coincident endpoints

Let $t=d$ and $P=\texttt{descend}\,Q\,d\,((n-d)/2)$. With $s=d$, the first
clause of `MixedGapStatement` and the absence of $(b,d)$ give
`MixedEndpoint.Gap` for $P$. By `normalize` with $l=(n-d)/2$, fact 2
yields $F_d^2P[\eta]\ne0$. Now apply `MixedEndpointStatement` to the
`Row` from `Data.endpoint`, this `Gap`, the occurrences `Data.induced`,
`Data.head` and `Data.member`, and this nonvanishing. It gives $\tau'$ with
`X.system.chain b n ((n-d)/2) τ = some τ'` and `X.system.deriv b d τ' = none`.
The identification of $\tau'$ with the row's class $v$ is not needed.

## Distinct endpoints

Let $d<t$. By parity, $t-2\ge d$, so take $s=t-2$ and
$P=\texttt{descend}\,Q\,(t-2)\,((n-(t-2))/2)$. By the second clause of
`MixedGapStatement` with `Data.induced` and `Data.head`, it suffices to
show $P[\eta]\ne0$. Suppose $P[\eta]=0$. Since $(n-(t-2))/2=(n-t)/2+1$,
`normalize` gives $(\texttt{above}\,F\,(t-2)\,((n-t)/2+1))[\eta]=0$.
Including the last length (`include_last`),
$$
\texttt{above}\,F\,(t-2)\,(l+1)=F_t^2\cdot\texttt{above}\,F\,t\,l .
$$
This contradicts fact 1, so the chain of $(n-(t-2))/2$ steps on $\tau$
does not return `none`.

The cited PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
