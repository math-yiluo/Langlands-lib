# The same scalar for two sums of local characters

Let $p,q$ be distributions on the two local test spaces. Write $U,L$
for the two support loci. For a family $(\chi_i,\psi_i)$ indexed by
copies and three sets of indices $B,W,D$, put

$$
A(y)=\sum_{i\in B}\chi_i(y),\qquad
F(t)=\sum_{i\in W}\psi_i(t),\qquad
T(y,t)=\sum_{i\in D}\chi_i(y)\psi_i(t).
$$

`HasKPMixedCancellation` requires finite support of the summands of $F$
on every test, with $F$ given by a distribution satisfying
`HasKPTraceRay` relative to $q$ on $L$. It requires finite support of
the summands of $T$ and $T(y,t)=-p(y)F(t)$ when $y$ is supported on
$U$ and $t$ is arbitrary. The ray condition includes detection of $q$.
`HasKPPairedTrace` also requires the transposed relation with the **same**
$D$, giving $T(y,t)=-A(y)q(t)$ for arbitrary $y$ and $t$ supported on
$L$. Sets in these abstract definitions need not be disjoint.

`HasKPPairedTrace.common_scalar` shows that there is one $c\ne0$ with
$A=cp$ on $U$, $F=cq$ on $L$, and $T(y,t)=-c p(y) q(t)$ on the
intersection of these test restrictions. Take detecting tests at both
places. Uniqueness of the sum over $D$ and commutativity of multiplication
give equality of the two expressions. Cancel $p(y)q(t)$ at that pair.

`kpMixedCancellation` derives the first relation from two families of
`HasKPTypeComparison` at distinct second places $b,w$, both different
from the common first place, and absence of an index matching everywhere.
Here $W$ consists of indices matching away from $w$ and $D$ of indices
missing precisely $b,w$. Select a member matching away from $w$ and
identify its fibre with $W$ by composing local equivalences. The finite
support assertion of `targetRay` applies to this fibre. Compare
`kpDoubleMissSum` with `HasKPTypeComparison.doubleMiss` on a detecting
first test and an arbitrary second test. Cancelling the first target
value identifies the distribution in the former with the whole fibre
sum. These are algebraic deductions from the comparison hypotheses.
