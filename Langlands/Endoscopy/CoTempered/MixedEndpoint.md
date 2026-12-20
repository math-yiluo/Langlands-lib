# The full derivative at the coincident endpoint

`MixedEndpointStatement` isolates a Jacquet calculation for the comparison on p. 135 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It is an auxiliary implication motivated by Lemmas 7.1.3, 7.6.1 and 7.6.2 and Theorems C.4.3 and C.4.4. In the intended case $x=y$, the GL block has the same Weil class as the mixed block and $n=2\alpha+1\ge d=2x+1$ with $n-d$ even. The mixed Arthur block has value one on the residual head. To apply the tempered derivative criterion one needs information on the **inner tempered constituent** instead.

## Operators and hypotheses

Work in the effective cone of a free Grothendieck group, represented by finitely supported functions $U\to\mathbb N$. Write $[j]$ for `atom j`. Let $F$ be the undivided derivative at $x$. Use $A,G,B$ for induction by the full segments of lengths $d,n,d-2$, respectively, with $B$ interpreted as the identity at $d=2$. The two single deletions from the length-$d$ segment give $L,R$, with $L$ corresponding to $\Delta([-(x-1),x])$. `Row` assumes the identities of `ECR.PairDerivative`.

Let $\sigma$ be the residual tempered base, $T$ its mixed head, and $v$ an occurrence in $A[\sigma]$ with $F[v]=[T]$ and $F[T]=0$. This is the derivative pattern of Theorem C.4.4(2) for the choice with opposite predecessor sign at multiplicity two. The assumptions include commutation on the base, $L[\sigma]=[T]+C_0$ with $A C_0$ tempered, and $B[T]$ supported on non-tempered classes. The latter two support conditions correspond to the two types of induction in Lemma 7.6.1.

Assume $L[v]=[h]+C$ with $h$ non-tempered and $C$ tempered. Among the classes in $A[\sigma]$ only $v$ gives a standard module containing $h$. Also assume that $F^3 C=0$ implies $F^2 C$ is supported on tempered classes. This is the odd-multiplicity input suggested by Theorem C.4.4(1) when the tempered terms have multiplicity three at length $d$.

`Gap` describes the chain $P$ of divided second derivatives lowering the added pair from $n$ to $d$, possibly an empty chain. It takes $G[\sigma],G[T]$ to $A[\sigma],A[T]$, respectively. On the indicated tempered constituents it agrees with `DerivativeSystem.chain` and commutes with $L$. At length $d$ the full derivative on that tempered row vanishes exactly when $F^2$ does.

## Selection

Take an inner tempered constituent $\tau$ of $G[\sigma]$ and a common constituent $\eta$ of $L[\tau]$ and $G[T]$. Assume the Jacquet occurrence $F^2P[\eta]\ne0$. The conclusion is that the chain on $\tau$ reaches $v$ and its next full derivative vanishes.

The calculation behind the implication is
$$
F^2 L[v] = 2 B[T] = F^2 A[T],\qquad F^3 L[v]=0.
$$
The support conditions place all of $F^2 L[v]$ on the contribution from $h$. Commutation places $h$ in $A[T]$. Hence any part of $A[T]$ with nonzero second derivative must contain $h$, including $P[\eta]$. Uniqueness of the inner class then identifies the end of the chain. The implication leaves the occurrence for the chosen summand and the realization of these operators and support conditions as hypotheses.
