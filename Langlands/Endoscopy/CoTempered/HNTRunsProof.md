# Highest left derivatives before and within the doubled translates

`hntRuns` proves [HNTRunsStatement](HNTRuns.md) assuming
[MixedPointsStatement](MixedPoints.md). Write $D(c,r)$ for `doubled c r`.
Both inductions construct a `Run` on GL Langlands heads by specifying the
multisegment after each step and proving the corresponding `Highest` relation.
A run of length zero requires no witnesses.

**Before the translates.** For a run of length $\ell+1$, the bound
$y+(\ell+1)\le c$ gives $y<c$. The first clause of `MixedPointsStatement`
therefore gives a step from $a+D(c,r)$ to $a'+D(c,r)$, where $a'$ is
`leftDerivative a y`. The first equality in `Orders` identifies
the number of unmatched endings at $y$ with the prescribed order $k$.
The rest of `Orders` applies to the shortened multisegment at $y+1$.
Since $(y+1)+\ell\le c$, induction gives the remaining steps with the
doubled translates still in place.

**Within the translates.** Suppose $\ell+1\le r$ and the old multisegment
$a$ has no unmatched endings below $c+(\ell+1)$. Taking $j=0$ in the
second clause of `MixedPointsStatement` gives a step of order two at $c$
from $a+D(c,r)$ to $a+D(c+1,r-1)$. Now $\ell\le r-1$ and
$(c+1)+\ell=c+(\ell+1)$. Thus the same vanishing hypothesis on $a$
allows induction for the remaining $\ell$ steps starting at $c+1$.
