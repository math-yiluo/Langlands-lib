# Detecting the inner tempered label by the mixed head

`Langlands.Endoscopy.CoTempered.mixedEndpoint` proves
[`MixedEndpointStatement`](MixedEndpoint.md). The calculation isolates a
step in the comparison of Lemma 7.6.2 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, pp. 135–136. The support
conditions reflect the standard module argument of Lemma 7.6.1, pp. 133–135,
and the derivative patterns are motivated by Theorems C.4.3–4, pp. 174–176.
The proof takes the operator and support laws in `Row` and `Gap` and the
Jacquet occurrence of the selected summand as hypotheses.

## One head accounts for the second derivative

Write $[j]$ for `atom j` and $h$ for `Row.head`. In the effective cone,
$[j]\le z$ means precisely that the coefficient of $j$ in $z$ is nonzero
(`atom_le`). Every operator here preserves inequalities, since writing
$y=x+z$ gives $My=Mx+Mz$ (`map_mono`).

By `Row.inRow` and `Row.others`,
$$
[h]\le L[v]\le L(A[\sigma])=A(L[\sigma])=A[T]+A C_0.
$$
The last equality uses `Row.residual`. The support of $A C_0$ is tempered
and $h$ is non-tempered. Comparing the coefficient at $h$ therefore gives
$[h]\le A[T]$ (`head_le`).

For `head_second` use the [pair derivative identities](../ECR/PairDerivative.md).
Since $F[T]=0$, `full` gives $FA[T]=(L+R)[T]$, and `once` gives
$F^2A[T]=2B[T]$. On the other hand $F[v]=[T]$, so `left` and `inner` give
$$
FL[v]=L[T]+B[v],\qquad F^2L[v]=B[T]+B[T],\qquad F^3L[v]=0.
$$
In $L[v]=[h]+C$, nonnegative coefficients force $F^3C=0$.
Thus `Row.others` makes the support of $F^2C$ tempered. Each of its
constituents must also occur in $B[T]$, whose support is non-tempered by
`Row.inner`. Hence $F^2C=0$, proving $F^2[h]=F^2A[T]$.

Now let $z\le A[T]$ with $F^2z\ne0$. If the coefficient of $h$ in $z$
were zero, we would have $[h]+z\le A[T]$ coordinate by coordinate.
Applying $F^2$ would give $F^2A[T]+F^2z\le F^2A[T]$, forcing $F^2z=0$.
This proves $[h]\le z$ (`detect`) without a multiplicity bound on $A[T]$.

## Following the selected summand

Take $z=P[\eta]$. The two occurrences of $\eta$ and the identities
`Gap.mixed` and `Gap.commute` give
$$
z\le P(G[T])=A[T],\qquad z\le P(L[\iota\tau])=L(P[\iota\tau]).
$$
The assumed $F^2z\ne0$ now puts $h$ in $L(P[\iota\tau])$.
Also $P[\iota\tau]\le P(G[\sigma])=A[\sigma]$ by `Gap.base`.
By `Gap.lower` the chain of $(n-d)/2$ derivatives cannot return `none`,
since that would give $P[\iota\tau]=0$. If it returns `some τ'`, then
$P[\iota\tau]=[\iota\tau']$. Therefore $\iota\tau'$ occurs in $A[\sigma]$
and $h$ occurs in $L[\iota\tau']$. By `Row.unique` this forces $\iota\tau'=v$.
Finally $F^2[v]=F[T]=0$, so `Gap.full` yields `S.deriv b d τ' = none`.

The numerical bounds and parity specify the gap in the statement. The
argument uses only the supplied identities for that chain. When $n=d$,
[`DerivativeSystem.chain_zero`](NeighborSign.md) gives `some τ` immediately,
so the conclusion identifies $\iota\tau$ itself with $v$.

The cited PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
