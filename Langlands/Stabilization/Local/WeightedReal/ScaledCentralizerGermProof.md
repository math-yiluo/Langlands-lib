# From scaled pole coefficients to the real logarithmic table

`scaledCentralizerGerm` proves [`ScaledCentralizerGermStatement`](ScaledCentralizerGerm.md).
It constructs the unbarred chamber coefficients used in the recursion of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.2, p. 567 (4), as functions in the algebra of V.6.1,
pp. 564–565. The inputs include the ordinary root rays at the initial
Levi and the rank-one tests in the auxiliary groups of II.1.8 (5).
The theorem leaves the geometric realization of these tests and the
comparison with induced orbits in V.6.2 (3) separate.

## Restriction of the scaled roots

Write $p_L$ for orthogonal projection onto $L$. For $\alpha\in S$ the
scale $B(\alpha)^{-1}$ of II.1.8, p. 204, is a positive rational. If
$\delta=m\alpha$ with $m\in\mathbb Q_{>0}$, then
$p_L\delta=m p_L\alpha$, so a nonzero image of $\delta$ gives a nonzero
image of $\alpha$. `restrict_rays` therefore works with the sets of
**distinct nonzero** restrictions at each stage.

`scaled_rays` applies this argument successively on $A$, $b$ and $a$.
At $a$, `rays_trans` multiplies the rational factors from scaling and
from the given ordinary ray relation with the ambient roots $R$.
For any $L\le a$, `rays_below` uses `restrictedRoot_nested` to write
$p_L\delta=p_L(p_a\delta)$. If this is nonzero, the relation at $a$
applies, and projecting it gives the required ambient ray at $L$.
This step works for every subspace below $a$, before choosing a Levi.

## Two subtractions and a projection

For an ordinary root $\gamma$ of the auxiliary group, `rankOneLeading`
is the pole scalar times the test coroot. The coroot hypothesis places
this vector in $\mathbb R\gamma$. The lemma
[`splitRhoAux_mem_span`](../Weighted/ModifiedRhoProof.md) preserves
this property at every step of the recursion. Each term subtracted at
$\gamma$ lies in $\mathbb R(n\gamma)\subseteq\mathbb R\gamma$ for
some integer $n>1$. In `pole_line` this gives the line property for
`SplitRhoModel.ordinary`.

For a scaled restriction $\beta$ on $A$, `scaledLeading` sums those
ordinary coefficients with $\gamma=m\beta$ for $m\in\mathbb Q_{>0}$.
Thus `scaled_line` puts the first sum in II.1.8 (6), p. 206, in
$\mathbb R\beta$. `descend_line` applies `splitRhoAux_mem_span` again,
now for the subtraction on the scaled set $T_A$ given by `restrictedB S B A`.
Writing the resulting vectors as $s_\beta\beta$, descent gives
\[
 \rho(\delta)=\sum_{\beta\in T_A,\ p_b\beta=\delta}p_b(s_\beta\beta)
             =\sum_{\beta\in T_A,\ p_b\beta=\delta}s_\beta\delta.
\]
This proves the assertion for every $\delta\in b$, including zero and
values with empty fibre.

## Chamber values on each Levi interval

Let $T$ be the nonzero restrictions of $T_A$ to $b$. For each
$L$ in `leviSpaces R a`, `centralizer_table` uses $L\le a$ to apply
[`centralizerGerm`](CentralizerGermProof.md) to $T$ and $\rho$.
It chooses the ambient ray assignment and the scalars for the projection
of $\rho$ to $L$ in II.1.9 (3), pp. 209–211. A regular height $H$ then
has $\beta(H_L)\ne0$ for every nonzero restriction $\beta$ of $T$ to $L$.
The chamber calculation uses the base
$|\exp(\beta(H_L))-\exp(-\beta(H_L))|$ and the half spectral parameter.
It gives logarithmic membership for every column $J\le L$ in the Levi
interval and the constant function one for $J=L$.

The table takes these `centralizerLeviValue` functions on the specified
pairs and zero elsewhere. Since elements of `logFunctions R a` are
functions with a membership proof, equality of the underlying functions
gives $r(L,L)=1$ in the algebra itself.
