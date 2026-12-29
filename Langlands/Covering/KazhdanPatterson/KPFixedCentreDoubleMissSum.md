# An integral sum on the exact pair of mismatches

Let $a,b,w$ be distinct places of a finite set. Write $\chi_{j,v}$ for
the traces of a family of local irreducible models and $p_v$ for the
traces of the irreducible targets. A match at $v$ means equivalence to
the target there. Assume there is no index matching everywhere.
`kpDoubleMissTrace` retains the products $\chi_{j,b}(y)\chi_{j,w}(t)$
precisely for the indices $j$ missing $b,w$ and matching at every other
place. It gives zero elsewhere.

`kpDoubleMissSum` assumes `HasKPTypeComparison` at $a,b$ for every test
supported on $L_b$ detecting $p_b$, and at $a,w$ for every test supported
on $L_w$ detecting $p_w$. There is at least one detecting test of each
kind. The family of indexed models is the same throughout. Then there is
a distribution $\phi$ on the entire test space at $w$, proportional by a
nonzero constant to $p_w$ on $L_w$, with

$$
 \sum_{j\text{ missing exactly } b,w}
    \chi_{j,b}(y)\chi_{j,w}(t)=-p_b(y)\phi(t)
 \qquad(\operatorname{supp} y\subseteq L_b).
$$

The test $t$ is arbitrary. Only finitely many products are nonzero for
each pair $y,t$. The sum counts copies with multiplicity one per index.
No positivity or integrality of the proportionality constant is asserted.

## Proof

Take an index matching everywhere off $w$ by selection. Use the trace
sum over its fibre as $\phi$. Theorem `HasKPTypeComparison.targetRay`
supplies finiteness for arbitrary $t$ and proportionality on $L_w$.
For a detecting $y$, `HasKPTypeComparison.mixed` gives total zero on the
indices missing $w$ and matching off the pair. Those among them matching
at $b$ are exactly the selected fibre, since no member matches at all
places. They contribute $p_b(y)\phi(t)$. Subtraction gives the formula
by `HasKPTypeComparison.doubleMiss`. If $p_b(y)=0$, add a detecting test
supported on $L_b$ and subtract the two formulas. The union of the two
finite supports bounds the support of their difference.

This argument combines the target and vanishing fibre identities. It
uses no bound on the number of distinct types when a test varies. It does
require the two sets of type comparisons on one family.
