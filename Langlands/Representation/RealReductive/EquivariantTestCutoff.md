# Left translates and invariant cutoffs

These internal lemmas keep one source representation throughout approximation
by compactly supported tests in the order-zero trace formula. The motivation
is the approximation in Harish-Chandra, *Discrete series for semisimple Lie
groups II* (1966), Theorem 9 and its corollary, pp. 51–52.

Given a continuous homomorphism $j:K\to H$, `OrderZero.translate_space` starts
with continuous $f$ whose two-sided translates span a finite-dimensional space.
The span $E$ of its left translates by $j(K)$ lies in that space and contains
$f$. Its elements are continuous by linearity. Left translation pulls back to
a representation of $K$ on $E$. Point evaluations span the dual of $E$, so
continuity of each scalar coefficient follows from continuity of the functions
in $E$ and of $j$.

For compact $K$ and second countable locally compact $H$, take a compact
exhaustion of $H$. For each term $S$ choose a continuous compactly supported
function $0\le b\le 1$ equal to one on $S$. Use the cutoff
$$
 c(g)=\|k\mapsto b(j(k)g)\|_{C(K,\mathbb R)}.
$$
Currying and the norm give continuity. Right multiplication permutes $K$,
so $c$ is invariant under left translation by $j(K)$. It vanishes off the
compact set $j(K)^{-1}\operatorname{tsupp}(b)$, is bounded by one, and equals
one on $S$ by evaluation at the identity.

`OrderZero.pairing_zero` applies vanishing on continuous compactly supported
equivariant families to the maps $x\mapsto cx$ on the given translation space.
If $f\in E$ and $fD$ is integrable, the resulting integrands $cfD$ are dominated
by $|fD|$ and eventually equal $fD$ at each point. Thus $\int_H fD=0$.
