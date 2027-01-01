# Recovering the elementary costs and their maximum

`nonstandardBound` proves [NonstandardBoundStatement](NonstandardBound.md).
It recovers the integer $N$ of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, III.6.1, p. 376, used for induction in
vol. 2, VI.5.8, pp. 703–704. The proof takes the scale profiles and the
agreement of the degrees with Galois orbit lengths as hypotheses.

## Computing the five costs

For two scales $a,ra$ with $a>0$ and $r>1$, a vertex admits another
vertex of strictly smaller scale precisely when its scale is $ra$.
The equivalence on these subtypes gives the count $m$ in `TwoScales.card`.
For the constant profile the counted subtype is empty, so `cost` is zero.
For $G_2$ there is a vertex of scale $a$ by hypothesis and one of scale
$3a$ because the upper level set has cardinality one. Thus $2a<3a$
triggers the branch returning $28$.

When $r=2$, no pair satisfies $2b_i<b_j$. For the three profiles with
this ratio, `Profile.cost_eq` uses the count $m$ and the rank $n$.

- For $B_n,C_n$ the count is one, giving $(n+1)(2n+1)$.
- For $C_n,B_n$ with $n>2$ the count is $n-1>1$, giving $4n^2-1$.
  At $n=2$ the count is one, as for $B_2,C_2$, and both formulas give $15$.
- For $F_4$ the count is two and the rank is four. Neither $m=1$ nor
  $m+1=n$ holds, so the remaining branch gives $78$.

## Reindexing, rescaling and products

A bijection carrying scales to a common positive multiple induces a
bijection on the counted subtypes. Both cardinalities used by `cost`
are therefore unchanged. Multiplication by a positive number also
preserves and reflects $2b_i<b_j$. This proves `cost_congr` without
any profile or finiteness hypothesis.

For each vertex $i$ choose a factor $\ell$ supplied by the first clause of
`Describes`. Its profile and degree give the equality
$$
  \operatorname{degree}(i)\,\operatorname{cost}(\operatorname{scales}(T,i))
  = d_\ell\,\operatorname{Kind.cost}(k_\ell).
$$
Taking the supremum over vertices bounds `inductionBound T` by the
maximum over factors. Conversely the second clause supplies such a vertex
for every factor with nonzero elementary cost. Each remaining factor
contributes zero, a lower bound for the supremum even for an empty diagram.
This gives the opposite inequality.
