# The coefficient of an untwisted derivative

The calculation concerns the last assertion of Remark C.4.6 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, p. 177, using the structure
formula of Theorem C.1.1. The distinction between the entire induced
class and an individual summand matters here.

`UnitaryDerivative F A c` assumes $FA=AF+c$ on the positive cone. Here
$A$ induces with a fixed unitary cuspidal representation and $F$ projects
the Jacquet module to this class. In the structure formula $c=2$ when
both ends contribute to the same class and $c=1$ when only one does.
`power` moves one induction past $n+1$ derivatives by induction on $n$.
If $Fw=0$ and $F^nv=n!m w$, `iterate` consequently gives

$$F^{n+l} A^l v=(n+l)!c^l m w.$$

In particular, `whole` gives the coefficient $c^k$ after dividing by
$k!$ on $A^k w$ with $Fw=0$. This applies to an individual irreducible
if its class is that entire induction.

For $w=[r]$ and $[p]\le A[r]$, assume $[r]\le F[p]$ as given by
reciprocity for a subrepresentation. `constituent` bounds $F[p]$ between
$[r]$ and $c[r]$, so it equals $m[r]$ for $1\le m\le c$. If $c=2$,
$A[r]=[p]+[q]$ and both constituents have this lower bound, `split`
forces each coefficient to be one by adding the bounds. `after_split`
then gives

$$F^{l+1} A^l[p]=(l+1)!2^l [r].$$

Thus in this split situation the coefficient on one branch after division
is $2^{k-1}$ for $k=l+1$. The $2^k$ of the remark applies to the sum
under these hypotheses. This module proves the conditional calculation.
It does not establish an instance of splitting, identify a specific packet,
or derive the Jacquet and reciprocity hypotheses for actual representations.
