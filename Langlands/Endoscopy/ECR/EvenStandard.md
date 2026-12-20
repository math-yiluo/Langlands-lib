# The standard quotient for the even predecessor

This module implements the deduction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
Theorem C.4.4(2), pp. 175–176. It uses the highest derivative argument of
Lemma C.2.2. Write $F$ for the undivided derivative at exponent $x>0$,
$d=2x+1$, and $k=2+2\ell$ for the multiplicity of the block $(b,d)$.
The calculation assumes vanishing at order $k$, both on the packet side
and for the power of $F$.

## Multiplicities

`PreviousDerivative.even_single` starts with the single derivative $[q]$
at multiplicity two and the identity

$$F^{k-1}[\sigma]=(k-1)!B^\ell[q]$$

from `PreviousDerivative.even`. Here $B$ induces by the shortened segment
$[1-x,x-1]$, interpreted as the identity for $d=2$. This formula supplies
factorial divisibility. The highest derivative bound in `PreviousDerivative.single`
then gives $B^\ell[q]=[z]$ and the exact power on $[\sigma]$.

## Inductions and the quotient

`EvenStandard` specifies the groups and models and the following inputs.
The two derivatives are supported on admissible labels of the appropriate
ranks. At multiplicity two the reciprocity input gives a nonzero intertwiner
from $q$ to the negative segment induction $N_0$ on the residual member $r$.
The shorter segment induction preserves inclusions and realizes a singleton
class as the indicated model. Reordering the nested segments identifies
the induction of $N_0$ with $N(\tau)$ whenever $B^\ell[r]=[\tau]$.
Here $N(\tau)$ and $P(\tau)$ are intended as the inductions of the segments
$[-x,x-1]$ and $[1-x,x]$ with tempered tail $\tau$. The data include the
MVW isomorphisms and vanishing of maps from tempered irreducibles into
the negative induction. Verification of these inputs for actual parabolics
is separate from this deduction.

`embedding` uses irreducibility of the source at multiplicity two, transports
the resulting injection by induction, then composes with the two model
isomorphisms to obtain $z\hookrightarrow N(\tau)$. `tail` obtains $\tau$ and
its generator values by `EvenRestriction.tail`. The injection excludes
temperedness. Applying `MVWExchange.head` identifies $z$ with the simple
head of $P(\tau)$. Finally `DerivativeRank.divided_single` and extension of
the index set from admissible to all irreducible classes give precisely
one copy of $[z]$ in the integral divided derivative. The conclusion retains
the negative segment injection as well.
